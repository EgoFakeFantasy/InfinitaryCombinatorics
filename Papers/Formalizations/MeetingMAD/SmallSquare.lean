import Formalizations.MeetingMAD.SmallClique

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants
theorem mixed_box_small_family_escape (ks : List ℕ) (hks : 0 < ks.sum)
    (R : Bank BoxTuple) (hR : BoxPositive ks R)
    (F : Set (Bank BoxTuple)) (hb : #F < boundingNumber) (hsp : #F < R0.splittingNumber) (hs : ∀ A ∈ F, BoxSmall ks A) :
    ∃ T, (∀ n, T n ⊆ R n) ∧ BoxPositive ks T ∧ ∀ A ∈ F, TailDisjoint T A := by
  classical
  choose row hrow size hsize pools hpools hcomplete using hR
  let idx : ℕ → ℕ := Nat.rec (row 0 0) (fun j v => row (j+1) (v+1))
  let arg : ℕ → ℕ := fun j => match j with
    | 0 => 0
    | i+1 => idx i + 1
  have hidx (j : ℕ) : idx j = row j (arg j) := by cases j <;> rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun j => by
    rw [hidx (j+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hrow (j+1) (arg (j+1))))
  let k := fun j => size j (arg j)
  let U := fun j => pools j (arg j)
  have hk (j : ℕ) : j < k j := hsize j (arg j)
  have hU (j : ℕ) : PartsSizes (List.replicate ks.length (k j)) (U j) :=
    hpools j (arg j)
  have hRU (j : ℕ) : CompleteBox ks (U j) (R (idx j)) := by
    rw [hidx]
    exact hcomplete j (arg j)
  choose fs hfs using (fun j => exists_coordMaps ks (U j) (k j) (k j) le_rfl (hU j))
  let V : VertexBank := fun j => Finset.range (k j)
  let g : ℕ → Finset ℕ → BoxTuple := fun j => groupedMap ks (fs j)
  let φ : Bank BoxTuple → Bank (Finset ℕ) := fun A j =>
    { e ∈ edgeDomain ks.sum (V j) | g j e ∈ A (idx j) }
  have hmono : ∀ A B, TailSubset A B → TailSubset (φ A) (φ B) := by
    intro A B hab
    obtain ⟨N,hN⟩ := hab
    exact ⟨N,fun j hj e he => ⟨he.1,hN (idx j) (hj.trans (hstrict.id_le j)) he.2⟩⟩
  have hgV : Growing V := by
    intro K N
    let j := max K N
    refine ⟨j,le_max_right _ _,?_⟩
    change K < (Finset.range (k j)).card
    rw [Finset.card_range]
    exact lt_of_le_of_lt (le_max_left _ _) (hk j)
  have hadm : ∀ A ∈ φ '' F, Admissible (fun j => edgeDomain ks.sum (V j)) A := by
    rintro _ ⟨A,hA,rfl⟩ j e he
    exact he.1
  have hsmall : ∀ A ∈ φ '' F, Small (fun j => cliqueRank ks.sum (V j)) A := by
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨K,N,hN⟩ := hs A hA
    refine ⟨ks.length*(K+1),N,fun j hj => ?_⟩
    apply cliqueRank_le_iff.mpr
    intro X hXV hX
    by_contra! hcard
    obtain ⟨p,hp,hbox⟩ := groupedMap_box ks (fs j) X (hfs j).length_eq
      (K+1) (by omega)
    apply hN (idx j) (hj.trans (hstrict.id_le j)) (K+1) (by omega)
    refine ⟨p,hp,fun t ht => ?_⟩
    obtain ⟨e,he,rfl⟩ := hbox t ht
    exact (hX e he.1 he.2).2
  have hfull : Positive (fun j => cliqueRank ks.sum (V j))
      (fun j => edgeDomain ks.sum (V j)) := by
    intro K N
    obtain ⟨j,hj,hbig⟩ := hgV K N
    refine ⟨j,hj,?_⟩
    change K < cliqueRank ks.sum (V j) (edgeDomain ks.sum (V j))
    rwa [cliqueRank_full]
  obtain ⟨S,_,hS,hpos,hdis⟩ := clique_small_family_escape ks.sum hks V _ hfull
    (φ '' F) (mk_image_le.trans_lt hb) (mk_image_le.trans_lt hsp) hsmall
  let T : Bank BoxTuple := fun n => {t | ∃ j, idx j = n ∧ t ∈ g j '' S j}
  refine ⟨T,?_,?_,?_⟩
  · intro n t ht
    obtain ⟨j,rfl,e,he,rfl⟩ := ht
    exact hRU j _ (groupedMap_member (hfs j) (hS j he))
  · intro K N
    obtain ⟨j,hj,hbig⟩ := hpos (ks.length*(K+1)) N
    change ks.length*(K+1) < cliqueRank ks.sum (V j) (S j) at hbig
    obtain ⟨X,hXV,hX,hcard⟩ := exists_cliqueRank_witness (by exact lt_of_le_of_lt (Nat.zero_le _) hbig)
    obtain ⟨p,hp,hbox⟩ := groupedMap_box ks (fs j) X (hfs j).length_eq
      (K+1) (by omega)
    refine ⟨idx j,hj.trans (hstrict.id_le j),K+1,by omega,p,hp,?_⟩
    intro t ht
    obtain ⟨e,he,rfl⟩ := hbox t ht
    exact ⟨j,rfl,e,hX e he.1 he.2,rfl⟩
  · intro A hA
    obtain ⟨N,hN⟩ := hdis (φ A) ⟨A,hA,rfl⟩
    refine ⟨idx N,fun n hn => Set.disjoint_left.mpr ?_⟩
    intro t ht hAt
    obtain ⟨j,rfl,e,he,rfl⟩ := ht
    have hj : N ≤ j := by
      by_contra! hh
      exact not_lt_of_ge hn (hstrict hh)
    exact Set.disjoint_left.mp (hN j hj) he ⟨hS j he,hAt⟩

theorem square_small_family_uniform_escape (R : Bank BoxTuple) (hR : SquarePositive R)
    (F : Set (Bank BoxTuple)) (hb : #F < boundingNumber) (hsp : #F < R0.splittingNumber) (M : ℕ) (hM : ∀ A ∈ F, SquareCap A M) :
    ∃ S, (∀ n, S n ⊆ R n ∩ SquareDomain n) ∧ SquarePositive S ∧
      ∀ A ∈ F, TailDisjoint S A := by
  classical
  let d := M+1
  have hd : 0 < d := by dsimp [d]; omega
  choose row hrow m hm hmSquare using hR
  let idx : ℕ → ℕ := Nat.rec (row d 0) (fun j v => row (2*(j+1)+d) (v+1))
  let threshold : ℕ → ℕ := fun j => 2*j+d
  let arg : ℕ → ℕ := fun j => match j with
    | 0 => 0
    | i+1 => idx i + 1
  have hidx (j : ℕ) : idx j = row (threshold j) (arg j) := by
    cases j <;> simp [idx,threshold,arg]
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun j => by
    rw [hidx (j+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hrow _ _))
  let k := fun j => m (threshold j) (arg j)
  have hk (j : ℕ) : 2*j+d < k j := hm _ _
  have hSquare (j : ℕ) : HasSquare (idx j) (k j) (R (idx j)) := by
    rw [hidx]
    exact hmSquare _ _
  have hkn (j : ℕ) : k j ≤ idx j := (hSquare j).1
  have hWitness (j : ℕ) :
      ∃ pools, PartsSizes (List.replicate (k j) (2*k j)) pools ∧
        CompleteBox (List.replicate (k j) (k j)) pools (prefixImage (idx j) (k j) (R (idx j))) := by
    simpa only [HasBox,List.length_replicate] using (hSquare j).2
  choose pools hp hcomplete using hWitness
  choose A B hA hres hunion using (fun j => square_reserve (hp j))
  let P : Bank BoxTuple := fun j => {t | BoxMember (List.replicate d d) ((A j).take d) t}
  have hP : BoxPositive (List.replicate d d) P := by
    intro K N
    let j := max K N
    have hsz : PartsSizes (List.replicate (k j) (k j)) (A j) := by
      have hsz := (hres j).usable_size
      rwa [hA j] at hsz
    refine ⟨j,le_max_right _ _,k j,by have := hk j; dsimp [j] at *; omega,(A j).take d,?_,?_⟩
    · simpa only [List.length_replicate] using
        partsSizes_take hsz (show d ≤ k j by have := hk j; omega)
    · exact fun t ht => ht
  let ψ : Bank BoxTuple → Bank BoxTuple := fun Q j => prefixImage (idx j) d (Q (idx j))
  have hmono : ∀ Q U, TailSubset Q U → TailSubset (ψ Q) (ψ U) := by
    intro Q U hQU
    obtain ⟨N,hN⟩ := hQU
    exact ⟨N,fun j hj => Set.image_mono (Set.inter_subset_inter_left _
      (hN (idx j) (hj.trans (hstrict.id_le j))))⟩
  have hsmall : ∀ Q ∈ ψ '' F, BoxSmall (List.replicate d d) Q := by
    rintro _ ⟨Q,hQ,rfl⟩
    obtain ⟨K,N,hN⟩ := squareSmall_projection (hM Q hQ) (show M < d by omega)
    exact ⟨K,N,fun j hj l hl => hN (idx j) (hj.trans (hstrict.id_le j)) l hl⟩
  have hsig : 0 < (List.replicate d d).sum := by
    simp [List.sum_replicate]
  obtain ⟨T,hT,hTpos,hTdis⟩ := mixed_box_small_family_escape _ hsig P hP
    (ψ '' F) (mk_image_le.trans_lt hb) (mk_image_le.trans_lt hsp) hsmall
  let S : Bank BoxTuple := fun n =>
    {leaf ∈ R n ∩ SquareDomain n | ∃ j, idx j = n ∧ truncTuple d d leaf ∈ T j}
  refine ⟨S,fun n leaf hl => hl.1,?_,?_⟩
  · intro K N
    let h := max (K+1) d
    obtain ⟨j,hj,b,hb,hbox⟩ := hTpos (2*h) (max N h)
    obtain ⟨p,hp',hpT⟩ := hbox
    have hp'' : PartsSizes (List.replicate d b) p := by
      simpa only [List.length_replicate] using hp'
    have hLift := selected_square_lift hd (show d ≤ h by dsimp [h]; omega)
      (show 2*h ≤ k j by have := hk j; omega) (hkn j) (show 2*h ≤ b by omega)
      (hA j) (hres j) (hunion j) (hcomplete j) hp'' hpT
      (fun t ht => hT j ht)
    refine ⟨idx j,(show N ≤ j by omega).trans (hstrict.id_le j),h,by dsimp [h]; omega,?_⟩
    exact hLift.mono (fun leaf hl => ⟨hl.1,j,rfl,hl.2⟩)
  · intro Q hQ
    obtain ⟨N,hN⟩ := hTdis (ψ Q) ⟨Q,hQ,rfl⟩
    refine ⟨idx N,fun n hn => Set.disjoint_left.mpr ?_⟩
    intro leaf hl hQleaf
    obtain ⟨hleaf,j,rfl,htrunc⟩ := hl
    have hj : N ≤ j := by
      by_contra! hh
      exact not_lt_of_ge hn (hstrict hh)
    exact Set.disjoint_left.mp (hN j hj) htrunc ⟨leaf,⟨hQleaf,hleaf.2⟩,rfl⟩

/-- The uniform cap is only used on each separate actual small-family
cohort. The countable sequence of positive refinements combines all
cohorts by the previously proved square positive pseudointersection. -/
theorem square_small_family_escape (R : Bank BoxTuple) (hR : SquarePositive R)
    (F : Set (Bank BoxTuple)) (hb : #F < boundingNumber) (hsp : #F < R0.splittingNumber)
    (hs : ∀ A ∈ F, SquareSmall A) :
    ∃ S, (∀ n, S n ⊆ R n ∩ SquareDomain n) ∧ SquarePositive S ∧
      ∀ A ∈ F, TailDisjoint S A := by
  classical
  let cohort (M : ℕ) := {A ∈ F | SquareCap A M}
  have hsub (M : ℕ) : cohort M ⊆ F := fun _ h => h.1
  let State := {Q : Bank BoxTuple // SquarePositive Q}
  have step (M : ℕ) (Q : State) :
      ∃ U : State, (∀ n, U.val n ⊆ Q.val n ∩ SquareDomain n) ∧
        ∀ A ∈ cohort M, TailDisjoint U.val A := by
    obtain ⟨U,hU,hp,hdis⟩ := square_small_family_uniform_escape Q.val Q.property
      (cohort M) ((mk_le_mk_of_subset (hsub M)).trans_lt hb)
      ((mk_le_mk_of_subset (hsub M)).trans_lt hsp) M (fun A hA => hA.2)
    exact ⟨⟨U,hp⟩,hU,hdis⟩
  choose next hnext hdis using step
  let chain : ℕ → State := Nat.rec ⟨R,hR⟩ (fun M Q => next M Q)
  let Q : ℕ → Bank BoxTuple := fun M => (chain (M+1)).val
  have hnest : ∀ M n, Q (M+1) n ⊆ Q M n := fun M n =>
    (hnext (M+1) (chain (M+1)) n).trans inter_subset_left
  have hanti : Antitone Q := antitone_nat_of_succ_le hnest
  obtain ⟨S,hS,hp,hTail⟩ := squarePositive_diagonal Q (fun M => (chain (M+1)).property)
    (fun i j hij => ⟨0,fun n _ => hanti hij n⟩)
  refine ⟨S,fun n => (hS n).trans (hnext 0 (chain 0) n),hp,?_⟩
  intro A hA
  obtain ⟨M,hM⟩ := hs A hA
  obtain ⟨N,hN⟩ := hTail M
  obtain ⟨L,hL⟩ := hdis M (chain M) A ⟨hA,hM⟩
  exact ⟨max N L,fun n hn => (hL n (by omega)).mono_left (hN n (by omega))⟩

theorem actual_square_small_family_escape (R : Set SquarePoint)
    (hR : ¬squareIdeal.Small (fun x => x ∈ R))
    (F : Set (Set SquarePoint)) (hb : #F < boundingNumber) (hsp : #F < R0.splittingNumber)
    (hs : ∀ A ∈ F, squareIdeal.Small (fun x => x ∈ A)) :
    ∃ S ⊆ R, ¬squareIdeal.Small (fun x => x ∈ S) ∧ ∀ A ∈ F, (S ∩ A).Finite := by
  have hsmall : ∀ A ∈ trace SquareDomain '' F, SquareSmall A := by
    rintro _ ⟨A,hA,rfl⟩
    exact hs A hA
  obtain ⟨T,hTR,hpos,hdis⟩ := square_small_family_escape
    (trace SquareDomain R) ((squarePositive_iff_not_small _).2 hR)
    (trace SquareDomain '' F) (mk_image_le.trans_lt hb) (mk_image_le.trans_lt hsp) hsmall
  let S := assemble SquareDomain T
  have hEq : trace SquareDomain S = T :=
    trace_assemble (fun n => (hTR n).trans inter_subset_right)
  refine ⟨S,?_,?_,?_⟩
  · intro p hp
    exact ((hTR p.val.1 hp).1).choose_spec
  · change ¬SquareSmall (trace SquareDomain S)
    rw [hEq]
    exact (squarePositive_iff_not_small _).1 hpos
  · intro A hA
    apply (tailDisjoint_trace_iff squareDomain_finite S A).1
    rw [hEq]
    exact hdis (trace SquareDomain A) ⟨A,hA,rfl⟩

end Formalizations.MeetingMAD