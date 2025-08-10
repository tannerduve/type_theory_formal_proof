import Mathlib.Data.Finite.Defs
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Fintype.Card
/-
Chapter 1: Untyped Lambda Calculus
-/

namespace Untyped

-- Definition 1.3.2 the set Λ of all λ-terms

inductive Λ where
| var : String → Λ
| app : Λ → Λ → Λ
| abs : String → Λ → Λ
deriving DecidableEq
open Λ Multiset

-- Definition 1.3.5 (Multiset of subterms, Sub)
def subΛ : Λ → Multiset Λ
| var x       => ofList [var x]
| app t₁ t₂   => (ofList [app t₁ t₂]) + subΛ t₁ + subΛ t₂
| abs x t     => (ofList [abs x t]) + subΛ t

-- Lemma 1.3.6 - (Reflexivity) For all λ-terms M, M ∈ subΛ(M).
-- (Transitivity) If L ∈ subΛ(M) and M ∈ subΛ(N), then L ∈ subΛ(N)
lemma subrfl (M : Λ) : M ∈ subΛ M := by
induction M; all_goals simp [subΛ]

lemma subtrans (L M N : Λ)
(h₁ : L ∈ subΛ M) (h₂ : M ∈ subΛ N) : L ∈ subΛ N := by
induction N
· case var v =>
  cases h₂
  · exact h₁
  · contradiction
· case app t₁ t₂ ih₁ ih₂ =>
  simp [subΛ] at h₂ ⊢
  cases h₂
  · case inl eq =>
    rw [eq] at h₁
    simp [subΛ] at h₁; exact h₁
  · case inr h =>
    right
    cases' h with lt rt
    left; apply ih₁; exact lt
    right; apply ih₂; exact rt
· case abs v t ih =>
  simp [subΛ] at h₂
  cases' h₂ with lt rt
  rw [← lt]; exact h₁
  simp [subΛ]; right; apply ih; exact rt

/-
Definition 1.3.8 (Proper Subterm)
-/
def proper_subterm (L M : Λ) := L ∈ subΛ M ∧ L ≠ M

/-
Definition 1.4.1 FV, the set of free variables of a term
-/
def fv (t : Λ) : Set String :=
match t with
| var v => {v}
| app M N => fv M ∪ fv N
| abs x M => fv M \ {x}

@[simp] lemma fvars_var v : fv (var v) = {v} := rfl
@[simp] lemma fvars_app M N : fv (app M N) = fv M ∪ fv N := rfl
@[simp] lemma fvars_abs x M : fv (abs x M) = fv M \ {x} := rfl

/-
Definition 1.4.3 (Closed term; combinator; Λ⁰)
-/
def closed (M : Λ) := fv M = ∅
def Lam := {t : Λ // closed t}

/-
The set of binding variables in a term
-/
def bv (t : Λ) : Set String :=
match t with
| var _ => ∅
| app M N => bv M ∪ bv N
| abs x M => {x} ∪ bv M

@[simp] lemma bvars_var (v) : bv (var v) = (∅ : Set String) := rfl
@[simp] lemma bvars_app (M N) : bv (app M N) = bv M ∪ bv N := rfl
@[simp] lemma bvars_abs (x M) : bv (abs x M) = {x} ∪ bv M := rfl

/-
Definition 1.5.1 (Renaming): Let M^{x → y} denote the result of replacing every free
occurence of x in M by y. The relation 'renaming' (=ₐ) is defined as follows:
λx.M =ₐ λy.M^{x → y} provided that y is fresh in M
-/

/-
y is fresh in M if it is neither free nor binding
-/
def freshIn (y : String) (M : Λ) : Prop :=
  y ∉ fv M ∧ y ∉ bv M

/-
The notation M^{x → y} in the book. Replace every free occurence of x with y in M
-/
def renameFree (x y : String) (t₁ : Λ) : Λ :=
match t₁ with
| var v => if x = v then var y else var v
| app M N => app (renameFree x y M) (renameFree x y N)
| abs v M => if x = v then abs v M else abs v (renameFree x y M)

/-
Definition 1.5.2 α-equivalence
-/

inductive alpha_equiv : Λ → Λ → Prop where
| rename (x y : String) (M : Λ)
  (yfresh : freshIn y M) : alpha_equiv (abs x M) (abs y (renameFree x y M))
| app_congr_lt (M N L : Λ) : alpha_equiv M N → alpha_equiv (app M L) (app N L)
| app_congr_rt (M N L : Λ) : alpha_equiv M N → alpha_equiv (app L M) (app L N)
| abs_congr (z : String) (M N : Λ) : alpha_equiv M N → alpha_equiv (abs z M) (abs z N)
| refl (M : Λ) : alpha_equiv M M
| symm (M N : Λ) : alpha_equiv M N → alpha_equiv N M
| trans (M N L : Λ) : alpha_equiv M N → alpha_equiv N L → alpha_equiv M L

notation:50 t:50 " ≈α " u:50 => alpha_equiv t u

attribute [refl] alpha_equiv.refl
attribute [symm] alpha_equiv.symm
attribute [trans] alpha_equiv.trans

@[refl]
lemma alpha_equiv_refl (M : Λ) : M ≈α M := alpha_equiv.refl M
@[symm]
lemma alpha_equiv_symm (M N : Λ) : M ≈α N → N ≈α M := alpha_equiv.symm M N
@[trans]
lemma alpha_equiv_trans (M N L : Λ) : M ≈α N → N ≈α L → M ≈α L := alpha_equiv.trans M N L

lemma alpha_equiv.app_congr {M M' N N'} :
  alpha_equiv M M' → alpha_equiv N N' →
  alpha_equiv (app M N) (app M' N') :=
by
  intro h1 h2
  exact alpha_equiv.trans _ _ _ (alpha_equiv.app_congr_lt _ _ _ h1)
        (alpha_equiv.app_congr_rt _ _ _ h2)

lemma alpha_equiv.abs_rename {x y : String} {M : Λ}
  (hy : freshIn y M) :
  alpha_equiv (abs x M) (abs y (renameFree x y M)) :=
alpha_equiv.rename x y M hy
