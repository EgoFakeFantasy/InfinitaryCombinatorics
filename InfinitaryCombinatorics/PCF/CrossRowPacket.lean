import InfinitaryCombinatorics.PCF.StationaryTailClub

/-!
# Packet reflection with two source sets

The middle cuts may be absent from the smaller trace C. They must
belong to T, the source used for the second packet test. This
distinction lets us vary a cutoff while taking a countable club
intersection rather than intersecting stationary sets.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem RowPacket.cross {Z : Set (Point δ)} {j ε : Point δ} {n s : ℕ}
    (hB : JechSystem (rowArray k) B)
    (he : Z ⊆ T) (hi : i ∈ StrictLimitPoints Z)
    (hj : j ∈ C) (hle : ε < j) (hji : j < i)
    (hb : ∀ t ∈ Z, RowPacket k B C t n ε s)
    (h : ∀ m ≥ n, ∃ α < i, ∀ t ∈ T, α < t → t < i →
      (t,m+1) ∈ B (Order.succ (omegaStep (k i)))) :
    (j,n+1) ∈ B (Order.succ (omegaStep (k i))) := by
  classical
  let W := (Icc n s : Set ℕ)
  haveI : Finite W := (finite_Icc n s).to_subtype
  letI : Nonempty (Iio i) := ⟨⟨j,hji⟩⟩
  choose b hb' hu using fun m : W => h m.val m.property.1
  let f (m : W) : Iio i := ⟨b m,hb' m⟩
  obtain ⟨β,hβ⟩ := (finite_range f).bddAbove
  obtain ⟨t,ht,hlt,hti⟩ := hi.2 (max β.val j) (max_lt β.property hji)
  obtain ⟨hβt,hjt⟩ := max_lt_iff.mp hlt
  obtain ⟨m,hm,hm',hm''⟩ := hb t ht j hj hle hjt
  let x : W := ⟨m,hm,hm'⟩
  have hbt : b x ≤ β.val := hβ (mem_range_self x)
  exact hB.transitive _ (t,m+1) (hu x t (he ht) (hbt.trans_lt hβt) hti) hm''

theorem cross_packet_reflection
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hB : JechSystem (rowArray k) B)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hC : PcfProject.Stationary {t ∈ T | HighPackets k B C t}) :
    ∃ D : Set (Point δ), IsClub D ∧ ∀ i ∈ D, HighPackets k B T i →
      ∀ j ∈ C ∩ D, j < i → (j,0) ∈ B (Order.succ (omegaStep (k i))) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  let X := {t ∈ T | HighPackets k B C t}
  have hx : ∀ t ∈ X, HighPackets k B C t := fun _ ht => ht.2
  unfold HighPackets at hx
  choose! w hw' using hx
  obtain ⟨N,Y,hT,hs,hN⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω w
    hC
  have row (n : ℕ) := stationary_rowPacket (k := k) (B := B) (C := C) hd hu hs (max N n)
    (fun i hi => hw' i (hT hi) _ ((show w i = N from hN hi).trans_le (le_max_left _ _)))
  choose E he he' hex using row
  choose ε r hp using hex
  choose α hα using fun n => exists_gt (ε n)
  let Z (n) := StrictLimitPoints (E n) ∩ Ici (α n)
  have hz (n) : IsClub (Z n) := (strictLimitPoints_isClub hcf
    (stationary_isCofinal (he' n))).inter hcf (isClub_Ici _)
  refine ⟨⋂ n, Z n,IsClub.iInter hcf hω hz,?_⟩
  intro i hi htarget j hj hji
  have ha (t) := (hu.trans (hk t)).le
  have hb (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hr := rowArray_regular ha
  obtain ⟨s,hrows⟩ := htarget.rows
    ha hb hB (hw i)
  apply ((hB.closed _).subset : pcfClosure (rowArray k) (B (Order.succ (omegaStep (k i)))) ⊆ _)
  apply omegaStep_support (ha j) hr (hw j) (r := fun n => (j,n+1)) (fun _ => rfl)
  intro n
  let t := max n s
  have hi' := (mem_iInter.mp hi t).1
  have hj' : ε t < j := (hα t).trans_le (mem_iInter.mp hj.2 t).2
  refine ⟨max N t,(le_max_left n s).trans (le_max_right _ _),?_⟩
  exact RowPacket.cross hB (fun x hx => (hT (he t hx)).1) hi' hj.1 hj' hji (hp t)
    (fun m hm => hrows m (((le_max_right n s).trans (le_max_right _ _)).trans hm))

end InfinitaryCombinatorics.PCF
