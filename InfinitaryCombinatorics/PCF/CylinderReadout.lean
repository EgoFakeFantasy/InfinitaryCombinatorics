import InfinitaryCombinatorics.PCF.CylinderSplit

/-!
# Extending each genuine inner scale to the cylinder of all slots
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {E : Set I} {D : I → Ideal X}
  {L : Ideal X} {P : Ideal (X × ℕ)} {π : X → I}
  {a : X → Cardinal.{u}} {δ τ : Cardinal.{u}}

theorem stationCylinder_read (hl : L.IsProper) (ha : ∀ x, (a x).IsRegular)
    (hi : ℵ₀ ≤ δ) (hx : #X ≤ δ)
    (hp : L.Eventually fun x => δ < a x)
    (ht : HasTrueCofinality (frame a L) (length τ)) :
    HasTrueCofinality (frame (fun p => a p.1) (stationCylinder L)) (length τ) := by
  let b (x : X) := max (Order.succ δ) (a x)
  have hb (x) : (b x).IsRegular := by
    dsimp [b]
    rcases le_total (Order.succ δ) (a x) with h|h
    · rw [max_eq_right h]
      exact ha _
    rw [max_eq_left h]
    exact isRegular_succ hi
  have hm (x) : δ < b x := (Order.lt_succ δ).trans_le (le_max_left _ _)
  have he : L.Eventually fun x => a x = b x :=
    L.eventually_mono hp fun _ h' => (max_eq_right (Order.succ_le_of_lt h')).symm
  have hr := true_length_regular ha hl ht
  have ht' := tcf_of_eventual_eq ha hb hl hr he ht
  have hp' (x) : #X < b x := hx.trans_lt (hm x)
  have hX : #(X × ℕ) ≤ δ := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' hx hi).trans_eq (mul_eq_self hi)
  obtain ⟨B,hB⟩ := jech_9_5 hb hp'
  have hc := stationCylinder_proper hl
  have hq : L.Le ((stationCylinder L).pushforward Prod.fst) :=
    stationCylinder_push (fun _ h' => h')
  refine tcf_of_eventual_eq (fun z => hb z.1) (fun z => ha z.1) hc hr
    (hq _ (L.eventually_mono he fun _ h' => h'.symm)) ?_
  obtain ⟨hy,hn⟩ := (hB.readout_iff hb hp' hp' hl id).mp ht'
  exact (hB.readout_iff hb hp' (fun x => hX.trans_lt (hm x)) hc Prod.fst).mpr
    ⟨hq _ hy,fun _ h' => hq _ (hn _ h')⟩

end InfinitaryCombinatorics.PCF
