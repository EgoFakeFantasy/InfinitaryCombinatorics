import Formalizations.MeetingMAD.GrammarFiniteMap

namespace Formalizations.MeetingMAD

open Set

/-- A lower level of the grammar is witnessed in the actual encoded
image of every sufficiently high square packet. Permanently trivial
coordinates are fixed, whereas each essential coordinate receives its
own ordered map of the source vertex pool. -/
theorem GrammarEncoding.preserves {g ell n Q} (E : GrammarEncoding g ell n Q)
    {k t : ℕ} {R : Set BoxTuple} (hkel : k ≤ ell) (ht : 0 < t)
    (hfit : (g.r k).length ≤ t ∧ ∀ i < (g.r k).length,
      natAt (g.r k) i + natAt (g.e k) i ≤ t)
    (hR : HasSquare n t R) :
    PrefixLevel (g.r k) (g.e k) (E.encode '' R) := by
  classical
  obtain ⟨V,hV,hVsub,hVcl⟩ := square_level_prefix_witness ht hR
  have htn := hR.1
  let d := (g.r k).length
  have hdel : d ≤ (g.r ell).length := (g.rmono k ell hkel).take_length
  let w := fun i => natAt (g.r k) i + natAt (g.e k) i
  let P := fun i => takePart (partAt V i) (w i)
  have hVcard (i : ℕ) (hi : i < t) : (partAt V i).card = 2*t := by
    rw [hV.card_at i (by simpa using hi)]
    simp [natAt,List.getElem?_eq_getElem (show i < (List.replicate t (2*t)).length by simpa using hi)]
  have hPcard (i : ℕ) (hi : i < d) : (P i).card = w i :=
    (takePart_spec _ _ (by rw [hVcard i (hi.trans_le hfit.1)]; have := hfit.2 i hi; dsimp [w]; omega)).2
  let U : BoxTuple := List.ofFn (fun i : Fin d =>
    if Essential g i then (P i).map (E.maps i) else takePart (partAt Q i) (natAt (g.r k) i))
  have hUat (i : ℕ) (hi : i < d) : partAt U i =
      if Essential g i then (P i).map (E.maps i) else takePart (partAt Q i) (natAt (g.r k) i) :=
    partAt_ofFn _ i hi
  have hUlen : U.length = d := by simp [U]
  have hlow (i : ℕ) (hi : i < d) : natAt (g.r k) i ≤ natAt (g.r ell) i :=
    (g.rmono k ell hkel).at_le i hi
  have hz (i : ℕ) (he : ¬Essential g i) : natAt (g.e k) i = 0 := by
    by_contra hn
    exact he ⟨k,Nat.pos_of_ne_zero hn⟩
  have hUsize : PartsSizes (widths (g.r k) (g.e k)) U := by
    apply PartsSizes.of_at (by rw [widths_length (g.sameLength k),hUlen])
    intro i hi
    have hi' : i < d := by simpa [d,widths_length (g.sameLength k)] using hi
    rw [hUat i hi',widths_at (g.sameLength k) i hi']
    by_cases he : Essential g i
    · rw [ite_eq_left he,Finset.card_map,hPcard i hi']
    · rw [ite_eq_right he,hz i he,Nat.add_zero]
      exact (takePart_spec _ _ ((hlow i hi').trans_eq (E.fixed_card i (hi'.trans_le hdel) he).symm)).2
  refine ⟨U,hUsize,fun u hu => ?_⟩
  have hucard (i : ℕ) (hi : i < d) := hu.1.card_at i hi
  have hulen : u.length = d := hu.1.length_eq.symm
  -- Choose the actual preimage of a desired tuple in each essential
  -- coordinate, and a legal arbitrary tuple in each frozen coordinate.
  let S₀ : ℕ → Finset ℕ := fun i =>
    if Essential g i then (P i).filter (fun x => E.maps i x ∈ partAt u i)
    else takePart (P i) (natAt (g.r k) i)
  let S : BoxTuple := List.ofFn (fun i : Fin d => S₀ i)
  have hSlen : S.length = d := by simp [S]
  have hSat (i : ℕ) (hi : i < d) : partAt S i = S₀ i := partAt_ofFn _ i hi
  have hSsub (i : ℕ) (hi : i < d) : partAt S i ⊆ P i := by
    rw [hSat i hi]
    unfold S₀
    split
    · exact Finset.filter_subset _ _
    · exact takePart_subset _ _
  have hSmap (i : ℕ) (hi : i < d) (he : Essential g i) :
      (partAt S i).map (E.maps i) = partAt u i := by
    rw [hSat i hi]
    change ((if Essential g i then (P i).filter (fun x => E.maps i x ∈ partAt u i)
      else takePart (P i) (natAt (g.r k) i))).map (E.maps i) = partAt u i
    rw [ite_eq_left he]
    ext z
    constructor
    · intro hz'
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz'
      exact (Finset.mem_filter.mp hx).2
    · intro hz'
      have hzU := hu.2.part_at i hz'
      rw [hUat i hi,ite_eq_left he] at hzU
      obtain ⟨x,hx,hxz⟩ := Finset.mem_map.mp hzU
      exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,by rw [hxz]; exact hz'⟩,hxz⟩
  have hSs : PartsSizes (g.r k) S := by
    apply PartsSizes.of_at hSlen.symm
    intro i hi
    by_cases he : Essential g i
    · rw [← hucard i hi,← hSmap i hi he,Finset.card_map]
    · rw [hSat i hi]
      change (if Essential g i then (P i).filter _ else takePart (P i) (natAt (g.r k) i)).card = natAt (g.r k) i
      rw [ite_eq_right he]
      exact (takePart_spec _ _ (by rw [hPcard i hi]; dsimp [w]; omega)).2
  have hle : SignatureLE (g.r k) (List.replicate t t) := by
    apply SignatureLE.of_at_le (by simpa using hfit.1)
    intro i hi
    have hit : i < t := hi.trans_le hfit.1
    simp only [natAt,List.getElem?_eq_getElem (show i < (List.replicate t t).length by simpa using hit),List.getElem_replicate,Option.getD_some]
    change natAt (g.r k) i ≤ t
    have := hfit.2 i hi
    omega
  have hVfit : Fits (List.replicate t t) V := by
    apply Fits.of_uniform (K := 2*t) (Q := V) (by simpa using hV)
    simp [ht]
  let PV := projectedPools (g.r k) (List.replicate t t) V
  have hPVsize : PartsSizes (widths (g.r k) (List.replicate t t)) PV := by
    apply projectedPools_sizes hle (by rfl)
    have he : widths (List.replicate t t) (List.replicate t t) = List.replicate t (2*t) := by
      have aux : ∀ l k : ℕ, widths (List.replicate l k) (List.replicate l k) = List.replicate l (2*k) := by
        intro l k
        induction l with
        | zero => rfl
        | succ l ih => simp [List.replicate_succ,widths_cons,ih]; omega
      exact aux _ _
    rwa [he]
  have hPVlen : PV.length = d := by
    rw [← hPVsize.length_eq]
    simp [widths,List.length_zipWith,d,min_eq_left hfit.1]
  have hsub : PartsSubset S PV := by
    apply PartsSubset.of_at (hSlen.trans hPVlen.symm)
    intro i hi
    have hi' : i < d := by rwa [← hSlen]
    apply (hSsub i hi').trans
    rw [projectedPools_at hle hVfit i hi']
    have hit : i < t := hi'.trans_le hfit.1
    have hr : natAt (List.replicate t t) i = t := by
      simp [natAt,List.getElem?_eq_getElem (show i < (List.replicate t t).length by simpa using hit)]
    rw [hVcard i hit,hr]
    apply takePart_subset_takePart
    · have hw := hfit.2 i hi'
      dsimp [w]; omega
    · rw [hVcard i hit]
      have hw := hfit.2 i hi'
      omega
  obtain ⟨v,hv,hSv⟩ := (prefixBox_projection hle hVfit hSs).1 hsub
  obtain ⟨a,ha,hm⟩ := hVcl v hv
  have hSa := hSv.trans hm
  refine ⟨E.encode a,⟨a,ha.1,rfl⟩,?_⟩
  apply PrefixMatch.of_at (by rw [hulen,E.encode_length]; exact hdel)
  intro i hi
  have hi' : i < d := by rwa [← hulen]
  have hie : i < (g.r ell).length := hi'.trans_le hdel
  rw [E.encode_at a i hie]
  by_cases he : Essential g i
  · rw [ite_eq_left he,← hSmap i hi' he]
    apply InitialPart.map_ordered _ (E.strict i)
    apply InitialPart.nested (hSa.part_at i (by rwa [hSlen]))
      (takePart_spec _ _ ((E.fit.2 i hie).trans_eq (partAt_square_card ha.2 i (hie.trans_le E.fit.1)).symm)).1
    rw [hSs.card_at i hi',(takePart_spec _ _ ((E.fit.2 i hie).trans_eq (partAt_square_card ha.2 i (hie.trans_le E.fit.1)).symm)).2]
    exact hlow i hi'
  · rw [ite_eq_right he]
    have hsubset := hu.2.part_at i
    rw [hUat i hi',ite_eq_right he] at hsubset
    have hcap : natAt (g.r k) i ≤ (partAt Q i).card :=
      (hlow i hi').trans_eq (E.fixed_card i hie he).symm
    have hEq : partAt u i = takePart (partAt Q i) (natAt (g.r k) i) :=
      Finset.eq_of_subset_of_card_le hsubset (by rw [(takePart_spec _ _ hcap).2,hucard i hi'])
    rw [hEq]
    exact (takePart_spec _ _ hcap).1

end Formalizations.MeetingMAD