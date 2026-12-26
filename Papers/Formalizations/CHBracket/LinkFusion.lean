import Formalizations.CHBracket.Duo
import Formalizations.CHBracket.OmegaFusion

/-!
# Translating protected refinements across the ultrapower cut

The base change of parameter is the old part of the joint change of
parameter. The tail change is its new part, evaluated in that fibre.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

open Plan

def earlySet (S : Finset M.W) := S.preimage M.diag M.diag_inj.injOn
def lateSet (S : Finset M.W) : Finset M.Later :=
  S.preimage Subtype.val Subtype.val_injective.injOn

omit [OrderBot (Stage κ)] in
@[simp] theorem mem_early (i) (S : Finset M.W) : i ∈ M.earlySet S ↔ M.diag i ∈ S :=
  Finset.mem_preimage

omit [OrderBot (Stage κ)] in
@[simp] theorem mem_late (i : M.Later) (S : Finset M.W) : i ∈ M.lateSet S ↔ i.val ∈ S :=
  Finset.mem_preimage

namespace Link
variable {M} {r t : M.Star} {p q : Iter M.W}

theorem change (u : M.Link r p) (v : M.Link t q) (l : r ≤ t) (x y) :
    pull (u.mono v l) (M.weave x y) = M.weave (pull (Family.base_mono l) x)
      (pull (Family.tail_mono l x) y) := by
  apply q.chart.inj
  rw [apply_pull,u.output,v.output,apply_pull,apply_pull]

theorem pure (u : M.Link r p) (v : M.Link t q) (S : Finset M.W) (n : ℕ) :
    Family.Both (M.earlySet S) (M.lateSet S) n t r ↔ Plan.Pure (S,n) q p := by
  constructor
  · intro h
    refine ⟨u.mono v h.sub,fun z j hj => ?_⟩
    rw [← M.weave_parts z,u.change v h.sub]
    rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [weave_old,weave_old]
      exact h.1.agree _ _ ((M.mem_early _ _).mpr hj)
    rw [weave_new,weave_new]
    exact (h.2.tail _).agree _ _ ((M.mem_late _ _).mpr hj)
  intro h
  have l := u.reflect v h.sub
  refine ⟨⟨Family.base_mono l,fun x i hi => ?_⟩,Family.base_mono l,fun x =>
    ⟨Family.tail_mono l x,fun y i hi => ?_⟩⟩
  · have k := h.agree (M.weave x default) (M.diag i) ((M.mem_early _ _).mp hi)
    rw [u.change v l,weave_old,weave_old] at k
    exact k
  have k := h.agree (M.weave x y) i.val ((M.mem_late _ _).mp hi)
  rw [u.change v l,weave_new,weave_new] at k
  exact k

end Link

variable {C : Type}

structure Record (V : C → M.SquareB) where
  root : M.Star
  base : ℕ → Finset (Stage κ)
  guard : ℕ → Finset M.Later
  first : ∀ n, ⊥ ∈ guard n
  second : ∃ i, i ≠ ⊥ ∧ i ∈ guard 0
  decides : ∀ n, Family.Resolved V (base n) (guard n) n root

theorem record (V : C → M.SquareB) (tot : (⨆ e, V e) = ⊤) (r : M.Star) :
    ∃ d : M.Record V, d.root ≤ r := by
  obtain ⟨i,hi⟩ := exists_ne (⊥ : M.Later)
  let R (g : Guard M.W) (p : Iter M.W) :=
    ∃ t, M.Link t p ∧ Family.Resolved V (M.earlySet g.1) (M.lateSet g.1) g.2 t
  have down (g p q) (h : Plan.Pure g p q) (u : R g p) : R g q := by
    obtain ⟨t,link,hv⟩ := u
    exact ⟨_,M.separated q,Family.Resolved.down (((M.separated _).pure link _ _).mpr h) hv⟩
  have dense (g p) : ∃ q, Plan.Pure g p q ∧ R g q := by
    obtain ⟨t,l,h⟩ := Family.resolve V tot (M.earlySet g.1) (M.lateSet g.1) g.2 (M.separate p)
    exact ⟨_,((M.joined_link t).pure (M.separated p) _ _).mp l,t,M.joined_link t,h⟩
  obtain ⟨p,l,S,_,info⟩ :=
    Plan.omega_fusion (M.joined r) {(⊥ : M.Later).val,i.val} R down dense
  have ok (n) : Family.Resolved V (M.earlySet (S n)) (M.lateSet (S n)) n (M.separate p) := by
    obtain ⟨t,u,h⟩ := (info n).2.2
    exact Family.Resolved.down (((M.separated p).pure u _ _).mpr (.refl _ _)) h
  exact ⟨⟨M.separate p,M.earlySet ∘ S,M.lateSet ∘ S,
    fun n => (M.mem_late _ _).mpr ((info n).1 (by simp)),
    ⟨i,hi,(M.mem_late _ _).mpr ((info 0).1 (by simp))⟩,ok⟩,
    (M.separated p).reflect (M.joined_link r) l⟩

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
