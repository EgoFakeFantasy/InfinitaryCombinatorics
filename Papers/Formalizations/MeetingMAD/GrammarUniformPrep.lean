import Formalizations.MeetingMAD.GrammarMax
import Formalizations.MeetingMAD.PositiveDiagonal

namespace Formalizations.MeetingMAD

open Set

/-- The same ordered encoder preserves lower grammar witnesses already
present in a square carrier. This is stronger than preservation only of
full square ranks, and is used to prove hereditary uniformity. -/
theorem GrammarEncoding.preserves_prefix_level {g ell n Q} (E : GrammarEncoding g ell n Q)
    {k : ℕ} {R : Set BoxTuple} (hkel : k ≤ ell) (hRdom : R ⊆ SquareDomain n)
    (hR : PrefixLevel (g.r k) (g.e k) R) :
    PrefixLevel (g.r k) (g.e k) (E.encode '' R) := by
  classical
  obtain ⟨P,hP,hcl⟩ := hR
  let d := (g.r k).length
  have hdel : d ≤ (g.r ell).length := (g.rmono k ell hkel).take_length
  have hPcard (i : ℕ) (hi : i < d) : (partAt P i).card = natAt (g.r k) i + natAt (g.e k) i := by
    rw [hP.card_at i (by rw [widths_length (g.sameLength k)]; exact hi),widths_at (g.sameLength k) i hi]
  have hPsub : PartsSubset P (List.replicate d (Finset.range (2*n))) := by
    apply complete_pools_subset_general (g.arityPositive k) (PartsSizes.fits_widths (g.sameLength k) hP) (by simp [d])
    intro u hu
    obtain ⟨leaf,hleaf,hm⟩ := hcl u hu
    have hlen : u.length = d := hu.1.length_eq.symm
    apply PartsSubset.of_at (by simp [hlen])
    intro i hi
    have hi' : i < d := by rwa [← hlen]
    have he : partAt (List.replicate d (Finset.range (2*n))) i = Finset.range (2*n) := by
      simp [partAt,List.getElem?_eq_getElem (show i < (List.replicate d (Finset.range (2*n))).length by simpa using hi')]
    rw [he]
    exact (hm.part_at i hi).1.trans (partAt_square_subset (hRdom hleaf) i ((hi'.trans_le hdel).trans_le E.fit.1))
  let U : BoxTuple := List.ofFn (fun i : Fin d => if Essential g i then (partAt P i).map (E.maps i)
    else takePart (partAt Q i) (natAt (g.r k) i))
  have hUat (i : ℕ) (hi : i < d) : partAt U i = if Essential g i then (partAt P i).map (E.maps i)
      else takePart (partAt Q i) (natAt (g.r k) i) := partAt_ofFn _ i hi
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
  let S₀ : ℕ → Finset ℕ := fun i =>
    if Essential g i then (partAt P i).filter (fun x => E.maps i x ∈ partAt u i)
    else takePart (partAt P i) (natAt (g.r k) i)
  let S : BoxTuple := List.ofFn (fun i : Fin d => S₀ i)
  have hSlen : S.length = d := by simp [S]
  have hSat (i : ℕ) (hi : i < d) : partAt S i = S₀ i := partAt_ofFn _ i hi
  have hSsub (i : ℕ) (hi : i < d) : partAt S i ⊆ partAt P i := by
    rw [hSat i hi]
    unfold S₀
    split
    · exact Finset.filter_subset _ _
    · exact takePart_subset _ _
  have hSmap (i : ℕ) (hi : i < d) (he : Essential g i) :
      (partAt S i).map (E.maps i) = partAt u i := by
    rw [hSat i hi]
    change ((if Essential g i then (partAt P i).filter (fun x => E.maps i x ∈ partAt u i)
      else takePart (partAt P i) (natAt (g.r k) i))).map (E.maps i) = partAt u i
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
      change (if Essential g i then (partAt P i).filter _ else takePart (partAt P i) (natAt (g.r k) i)).card = natAt (g.r k) i
      rw [ite_eq_right he]
      exact (takePart_spec _ _ (by rw [hPcard i hi]; omega)).2
  have hPlen : P.length = d := hP.length_eq.symm.trans (widths_length (g.sameLength k))
  obtain ⟨a,ha,hSa⟩ := hcl S ⟨hSs,PartsSubset.of_at (hSlen.trans hPlen.symm)
    (fun i hi => hSsub i (by rwa [← hSlen]))⟩
  refine ⟨E.encode a,⟨a,ha,rfl⟩,?_⟩
  apply PrefixMatch.of_at (by rw [hulen,E.encode_length]; exact hdel)
  intro i hi
  have hi' : i < d := by rwa [← hulen]
  have hie : i < (g.r ell).length := hi'.trans_le hdel
  rw [E.encode_at a i hie]
  by_cases he : Essential g i
  · rw [ite_eq_left he,← hSmap i hi' he]
    apply InitialPart.map_ordered _ (E.strict i)
    apply InitialPart.nested (hSa.part_at i (by rwa [hSlen]))
      (takePart_spec _ _ ((E.fit.2 i hie).trans_eq (partAt_square_card (hRdom ha) i (hie.trans_le E.fit.1)).symm)).1
    rw [hSs.card_at i hi',(takePart_spec _ _ ((E.fit.2 i hie).trans_eq (partAt_square_card (hRdom ha) i (hie.trans_le E.fit.1)).symm)).2]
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

/-- Pad any finite source tuple into a legal artificial square row while
retaining every initial coordinate prefix. The new entries are strictly
after all physical source points. -/
def padPart (m : ℕ) (X : Finset ℕ) : Finset ℕ :=
  X ∪ (Finset.range (m-X.card)).map ⟨fun x => m+x,fun _ _ h => Nat.add_left_cancel h⟩

theorem padPart_spec {m : ℕ} {X : Finset ℕ} (hX : X ⊆ Finset.range m) :
    InitialPart X (padPart m X) ∧ (padPart m X).card = m ∧ padPart m X ⊆ Finset.range (2*m) := by
  classical
  let Y := (Finset.range (m-X.card)).map (⟨fun x => m+x,fun _ _ h => Nat.add_left_cancel h⟩ : ℕ ↪ ℕ)
  have hcard : X.card ≤ m := (Finset.card_le_card hX).trans_eq (Finset.card_range _)
  have hsep : Separated X Y := by
    intro x hx y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    have hx' := Finset.mem_range.mp (hX hx)
    change x < m+j
    omega
  refine ⟨⟨Finset.subset_union_left,fun x hx y hy => ?_⟩,?_,?_⟩
  · have hY : y ∈ Y := by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hy).1 with h | h
      · exact False.elim ((Finset.mem_sdiff.mp hy).2 h)
      · exact h
    exact hsep x hx y hY
  · change (X ∪ Y).card = m
    rw [Finset.card_union_of_disjoint hsep.disjoint]
    simp [Y]
    omega
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hX hx); omega)
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by change m+j < 2*m; omega)

noncomputable def padSquare (m : ℕ) (A : BoxTuple) : BoxTuple :=
  List.ofFn (fun i : Fin m => padPart m (partAt A i))

theorem padSquare_spec {m : ℕ} {A : BoxTuple} (hlen : A.length ≤ m)
    (hbound : ∀ X ∈ A, X ⊆ Finset.range m) :
    padSquare m A ∈ SquareDomain m ∧ PrefixMatch A (padSquare m A) := by
  classical
  have hpart (i : ℕ) : partAt A i ⊆ Finset.range m := by
    by_cases hi : i < A.length
    · unfold partAt
      rw [List.getElem?_eq_getElem hi]
      exact hbound _ (List.getElem_mem _)
    · simp [partAt,List.getElem?_eq_none (le_of_not_gt hi)]
  have hp (i : ℕ) (hi : i < m) : partAt (padSquare m A) i = padPart m (partAt A i) := partAt_ofFn _ i hi
  have he : (padSquare m A).length = m := by simp [padSquare]
  refine ⟨⟨he,fun X hx => ?_⟩,PrefixMatch.of_at (by rw [he]; exact hlen) ?_⟩
  · obtain ⟨i,hi,hXi⟩ := List.mem_iff_getElem.mp hx
    have him : i < m := by rwa [← he]
    have hi' : partAt (padSquare m A) i = X := by simp [partAt,List.getElem?_eq_getElem hi,hXi]
    rw [hp i him] at hi'
    rw [← hi']
    exact (padPart_spec (hpart i)).2
  · intro i hi
    rw [hp i (hi.trans_le hlen)]
    exact (padPart_spec (hpart i)).1

/-- Any finite physical source row can be embedded into one numerical
square row large enough for all its points and all ranks it can read. -/
theorem finite_row_padding (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hfin : ∀ n, (D n).Finite) (n : ℕ) :
    ∃ m ≥ n, LevelFit g (height n) m ∧
      ∀ A ∈ D n, padSquare m A ∈ SquareDomain m ∧ PrefixMatch A (padSquare m A) := by
  obtain ⟨B,_,hBd,hBw⟩ := grammar_level_bound g (height n)
  have hV : (⋃ A ∈ D n, ⋃ X ∈ (↑A.toFinset : Set (Finset ℕ)), (↑X : Set ℕ)).Finite :=
    (hfin n).biUnion (fun A _ => A.toFinset.finite_toSet.biUnion (fun X _ => X.finite_toSet))
  obtain ⟨M,hM⟩ := hV.bddAbove
  obtain ⟨L,hL⟩ := ((hfin n).image List.length).bddAbove
  let m := max n (max B (max (M+1) L))
  have hBm : B ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hLm : L ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMm : M+1 ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨m,le_max_left _ _,⟨hBd.trans hBm,fun i hi => by have := hBw i hi; omega⟩,fun A hA => ?_⟩
  apply padSquare_spec ((hL ⟨A,hA,rfl⟩).trans hLm)
  intro X hX x hx
  have hxV : x ∈ ⋃ A ∈ D n, ⋃ X ∈ (↑A.toFinset : Set (Finset ℕ)), (↑X : Set ℕ) :=
    Set.mem_iUnion₂.mpr ⟨A,hA,Set.mem_iUnion₂.mpr ⟨X,List.mem_toFinset.mpr hX,hx⟩⟩
  exact Finset.mem_range.mpr (by have := hM hxV; omega)

end Formalizations.MeetingMAD