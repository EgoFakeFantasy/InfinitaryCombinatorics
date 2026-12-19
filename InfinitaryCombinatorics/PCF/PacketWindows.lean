import Mathlib.Order.Interval.Finset.Nat
import InfinitaryCombinatorics.PCF.OmegaPrefixExcess

/-!
# Uniform windows of finite packet tests

For each input row we obtain one finite height window. Success on
that whole window at a cut propagates the input row into the ω+1
generator at that cut. The windows are chosen before the final cut.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {C : Set (Point δ)}

/-- At i the m-th row can be covered above some cutoff by finitely
many generators with labels at finite heights over kᵢ. -/
def HasPacket (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (C : Set (Point δ)) (i : Point δ) (m : ℕ) : Prop :=
  ∃ ε < i, ∃ r, RowPacket k B C i m ε r

/-- A finite test on the rows immediately above n controls the
whole earlier n-th row on a club, using only the tail of finite
heights inside the generator at the final cut. -/
theorem packet_window (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hB : JechSystem (rowArray k) B) (n : ℕ) :
    ∃ D : Set (Point δ), IsClub D ∧ ∃ r ≥ n, ∀ i ∈ D, i ∈ C →
      (∀ m ≥ n, (i,m+1) ∈ B (Order.succ (omegaStep (k i)))) →
      (∀ m ∈ Icc n r, HasPacket k B C i m) →
      ∀ j ∈ D, j ∈ C → j < i → (j,n+1) ∈ B (Order.succ (omegaStep (k i))) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := ((Ordinal.cof_toType δ.ord).trans hd.cof_ord).trans_ne hu.ne'
  let S := {i ∈ C | HasPacket k B C i n}
  by_cases hs : PcfProject.Stationary S
  · obtain ⟨E,he,hE,ε,r,hp⟩ := stationary_rowPacket hd hu hs n (k := k) (B := B)
      (C := C) (fun _ hi => hi.2)
    obtain ⟨α,hα⟩ := exists_gt ε
    have hD := (strictLimitPoints_isClub hcf (stationary_isCofinal hE)).inter hcf (PcfProject.isClub_Ici α)
    refine ⟨_,hD,max n r,le_max_left _ _,fun i hi _ ht hf j hj hc hji => ?_⟩
    have hr (m) (hm : n ≤ m) (hm' : m ≤ r) : ∃ β < i, ∀ t ∈ C, β < t → t < i →
        (t,m+1) ∈ B (Order.succ (omegaStep (k i))) := by
      obtain ⟨β,hβ,s,hp'⟩ := hf m ⟨hm,hm'.trans (le_max_right n r)⟩
      refine ⟨β,hβ,fun t htc hbt hti => ?_⟩
      obtain ⟨v,hv,_,hv'⟩ := hp' t htc hbt hti
      exact hB.transitive _ (i,v+1) (ht v (hm.trans hv)) hv'
    let W := (Icc n r : Set ℕ)
    haveI : Finite W := (finite_Icc n r).to_subtype
    letI : Nonempty (Iio i) := ⟨⟨j,hji⟩⟩
    choose b hb hu' using fun m : W => hr m.val m.property.1 m.property.2
    let f (m : W) : Iio i := ⟨b m,hb m⟩
    obtain ⟨β,hβ⟩ := (finite_range f).bddAbove
    obtain ⟨t,ht',hlt,hti⟩ := hi.1.2 (max β.val j) (max_lt β.property hji)
    obtain ⟨hβt,hjt⟩ := max_lt_iff.mp hlt
    obtain ⟨m,hm,hm',hm''⟩ := hp t ht' j hc (hα.trans_le hj.2) hjt
    let x : W := ⟨m,hm,hm'⟩
    have hbt : b x ≤ β.val := hβ (mem_range_self x)
    exact hB.transitive _ (t,m+1) (hu' x t (he ht').1 (hbt.trans_lt hβt) hti) hm''
  simp only [PcfProject.Stationary,not_forall] at hs
  obtain ⟨D,hD,h⟩ := hs
  exact ⟨D,hD,n,le_rfl,fun i hi hc _ hf =>
    (h ⟨i,⟨hc,hf n ⟨le_rfl,le_rfl⟩⟩,hi⟩).elim⟩

/-- Every excess at an ω+1 cut in T forces a failed finite packet
in *each* sufficiently late prescribed window. Only the starting
window may depend on the cut. -/
theorem packet_windows (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hB : JechSystem (rowArray k) B)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : IsClub C) :
    ∃ T ⊆ C, IsClub T ∧ ∃ R : ℕ → ℕ, (∀ n, n ≤ R n) ∧
      ∀ i ∈ T, OmegaPrefixExcess k T i →
        ∃ N : ℕ, ∀ n ≥ N, ∃ m ∈ Icc n (R n), ¬ HasPacket k B C i m := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose D hD he using packet_window (C := C) hd hu hB
  choose R hR hr using he
  have ht := hC.inter hcf (IsClub.iInter hcf hω hD)
  refine ⟨_,inter_subset_left,ht,R,hR,?_⟩
  intro i hi hex
  obtain ⟨ν,hν,hon⟩ := hex
  have ha (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hreg := rowArray_regular ha
  obtain ⟨s,hs⟩ := omegaStep_tail (ha i) hreg (rowArray_progressive ha hp) (hw i)
    (r := fun n => (i,n+1)) (fun _ => rfl) (hB.generates _)
  by_contra! hf
  let p (j : Point δ) := (j,0)
  have hpf (j) : #(Point δ) < rowArray k (p j) := (hp j).trans
    ((lt_omegaStep _).trans (Order.lt_succ _))
  apply hν.not_ge
  apply Order.lt_succ_iff.mp
  apply (below_iff_onSupport (a := rowArray k ∘ p) (fun j => hreg (p j))).mp
    ((hB.generates _).comap p hreg hpf).small
  apply hon.mono
  intro j hj
  change (j,0) ∈ B (Order.succ (omegaStep (k i)))
  apply ((hB.closed _).subset : pcfClosure (rowArray k) (B (Order.succ (omegaStep (k i)))) ⊆ _)
  apply omegaStep_support (ha j) hreg (hw j) (r := fun n => (j,n+1)) (fun _ => rfl)
  intro t
  obtain ⟨n,hn,hgood⟩ := hf (max s t)
  obtain ⟨hsn,htn⟩ := max_le_iff.mp hn
  exact ⟨n,htn,hr n i (mem_iInter.mp hi.2 n) hi.1 (fun m hm => hs m (hsn.trans hm))
    (fun m hm => hgood m hm) j (mem_iInter.mp hj.1.2 n) hj.1.1 hj.2⟩

end InfinitaryCombinatorics.PCF
