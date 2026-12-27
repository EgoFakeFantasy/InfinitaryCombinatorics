import Formalizations.MeetingMAD.Par

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants

theorem late_packet {Z : Set ℕ} (hZ : Z.Infinite) (j N : ℕ) :
    ∃ P : Finset ℕ, ∃ n ≥ N, n ∈ Z ∧ P.card = j+1 ∧
      P ⊆ Finset.range n ∧ ∀ x ∈ P, x ∈ Z ∧ j ≤ x := by
  have hTail : (Z \ (↑(Finset.range j) : Set ℕ)).Infinite :=
    hZ.diff (Finset.range j).finite_toSet
  obtain ⟨P,hP,hCard⟩ := hTail.exists_subset_card_eq (j+1)
  obtain ⟨n,hn,hlarge⟩ := exists_nat_gt_of_infinite hZ (max N (P.sup id))
  refine ⟨P,n,by omega,hn,hCard,?_,?_⟩
  · intro x hx
    have hs := Finset.le_sup (f := id) hx
    simp only [id_eq] at hs
    exact Finset.mem_range.mpr (by omega)
  · intro x hx
    obtain ⟨hxZ,hnot⟩ := hP hx
    refine ⟨hxZ,?_⟩
    change x ∉ Finset.range j at hnot
    rw [Finset.mem_range] at hnot
    omega

theorem max_insert_of_lt {P : Finset ℕ} {n : ℕ} (h : ∀ x ∈ P, x < n) :
    (insert n P).max' ⟨n,Finset.mem_insert_self _ _⟩ = n := by
  have hle : (insert n P).max' ⟨n,Finset.mem_insert_self _ _⟩ ≤ n := by
    apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · exact (h x hx).le
  exact le_antisymm hle (Finset.le_max' _ _ (Finset.mem_insert_self _ _))

/-- Arbitrary (not necessarily directed) families of fewer than min(b,s)
clique-small arrays have positive simultaneous escape on every raw.
The (r+1)-color includes the actual packet index as its last vertex. -/
theorem clique_small_family_escape (r : ℕ) (hr : 0 < r) (V : VertexBank)
    (R : Bank (Finset ℕ)) (hR : Positive (fun n => cliqueRank r (V n)) R)
    (F : Set (Bank (Finset ℕ))) (hb : #F < boundingNumber)
    (hs : #F < R0.splittingNumber)
    (hsmall : ∀ A ∈ F, Small (fun n => cliqueRank r (V n)) A) :
    ∃ T, (∀ n, T n ⊆ R n) ∧ Admissible (fun n => edgeDomain r (V n)) T ∧
      Positive (fun n => cliqueRank r (V n)) T ∧ ∀ A ∈ F, TailDisjoint T A := by
  classical
  obtain ⟨U,hUV,hg,hedge⟩ := growing_witness_bank hr hR
  choose row hrow hbig using hg
  let idx : ℕ → ℕ := Nat.rec (row 0 0) (fun j v => row (j+1) (v+1))
  let arg : ℕ → ℕ := fun j => match j with
    | 0 => 0
    | i+1 => idx i+1
  have hidx (j : ℕ) : idx j = row j (arg j) := by cases j <;> rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun j => by
    rw [hidx (j+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hrow _ _))
  have hcard (j : ℕ) : j ≤ (U (idx j)).card := by
    rw [hidx]
    exact (hbig _ _).le
  choose emb hemb using (fun j => exists_range_embedding j (U (idx j)) (hcard j))
  let c (A : F) (t : Finset ℕ) : Bool :=
    if ht : t.Nonempty then
      let n := t.max' ht
      if (t.erase n).map (emb n) ∈ A.val (idx n) then true else false
    else false
  obtain ⟨Z,_,hZ,hhom⟩ := par_small (r+1) hb hs Set.univ Set.infinite_univ c
  have hc_eval (A : F) (P : Finset ℕ) (n : ℕ) (hP : P ⊆ Finset.range n) :
      c A (insert n P) = (if P.map (emb n) ∈ A.val (idx n) then true else false) := by
    have hne : (insert n P).Nonempty := ⟨n,Finset.mem_insert_self _ _⟩
    have he := max_insert_of_lt (fun x hx => Finset.mem_range.mp (hP hx))
    have hn : n ∉ P := fun hx => (Nat.lt_irrefl _) (Finset.mem_range.mp (hP hx))
    have hErase : (insert n P).erase n = P := by
      ext x
      simp only [Finset.mem_erase,Finset.mem_insert]
      constructor
      · rintro ⟨hne,rfl | hx⟩
        · exact (hne rfl).elim
        · exact hx
      · intro hx
        exact ⟨fun h => hn (h ▸ hx),Or.inr hx⟩
    unfold c
    rw [dite_eq_left hne,he]
    dsimp only
    rw [hErase]
  have hzero (A : F) : ∃ M, ∀ t : Finset ℕ, t.card = r+1 →
      (↑t : Set ℕ) ⊆ Z → (∀ x ∈ t, M ≤ x) → c A t = false := by
    obtain ⟨M,b,hM⟩ := hhom A
    refine ⟨M,?_⟩
    have hb : b = false := by
      cases b
      · rfl
      · exfalso
        obtain ⟨K,N,hN⟩ := hsmall A.val A.property
        let j := max K M
        obtain ⟨P,n,hn,hNZ,hPc,hPr,hP⟩ := late_packet hZ j (max N M)
        let X := P.map (emb n)
        have hXU : X ⊆ U (idx n) := (Finset.map_subset_map.mpr hPr).trans (hemb n)
        have hcA : Clique r (A.val (idx n)) X := by
          intro e he hec
          obtain ⟨t,htP,htEq,htc⟩ := finite_map_preimage (emb n) he
          have htPr := htP.trans hPr
          have hnt : n ∉ t := fun hx => Nat.lt_irrefl _ (Finset.mem_range.mp (htPr hx))
          have htCard : (insert n t).card = r+1 := by
            rw [Finset.card_insert_of_notMem hnt,htc,hec]
          have htZ : (↑(insert n t) : Set ℕ) ⊆ Z := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hNZ
            · exact (hP x (htP hx)).1
          have htM : ∀ x ∈ insert n t, M ≤ x := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · omega
            · exact le_trans (le_max_right _ _) (hP x (htP hx)).2
          have hc1 := hM (insert n t) htCard htZ htM
          rw [hc_eval A t n htPr,htEq] at hc1
          by_contra hnot
          simp [hnot] at hc1
        have hbound := hN (idx n) (le_trans (show N ≤ n by omega) (hstrict.id_le n))
        have hcl := card_le_cliqueRank (hXU.trans (hUV _)) hcA
        change (P.map (emb n)).card ≤ cliqueRank r (V (idx n)) (A.val (idx n)) at hcl
        rw [Finset.card_map,hPc] at hcl
        change cliqueRank r (V (idx n)) (A.val (idx n)) ≤ K at hbound
        dsimp [j] at hcl
        omega
    exact fun t ht htZ htM => (hM t ht htZ htM).trans hb
  choose P n hn hnZ hPc hPr hP using (fun j N => late_packet hZ j N)
  let last : ℕ → ℕ := Nat.rec (n 0 0) (fun j v => n (j+1) (v+1))
  let ar : ℕ → ℕ := fun j => match j with
    | 0 => 0
    | i+1 => last i+1
  have hlast (j : ℕ) : last j = n j (ar j) := by cases j <;> rfl
  have hlastStrict : StrictMono last := strictMono_nat_of_lt_succ (fun j => by
    rw [hlast (j+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hn _ _))
  let rows : ℕ → ℕ := fun j => idx (last j)
  have hrows : StrictMono rows := hstrict.comp hlastStrict
  let X : VertexBank := fun j => (P j (ar j)).map (emb (last j))
  have hX (j : ℕ) : X j ⊆ U (rows j) := by
    apply (Finset.map_subset_map.mpr ?_).trans (hemb (last j))
    rw [hlast]
    exact hPr _ _
  have hXc (j : ℕ) : (X j).card = j+1 := by
    change ((P j (ar j)).map (emb (last j))).card = j+1
    rw [Finset.card_map,hPc]
  let T : Bank (Finset ℕ) := fun m => {e | ∃ j, rows j = m ∧ e ∈ edgeDomain r (X j)}
  refine ⟨T,?_,?_,?_,?_⟩
  · rintro m e ⟨j,rfl,he⟩
    exact hedge _ (edgeDomain_mono (hX j) he)
  · rintro m e ⟨j,rfl,he⟩
    exact edgeDomain_mono ((hX j).trans (hUV _)) he
  · intro K N
    let j := max K N
    have hCl : Clique r (T (rows j)) (X j) := fun e he hc => ⟨j,rfl,he,hc⟩
    have hle := card_le_cliqueRank ((hX j).trans (hUV _)) hCl
    rw [hXc] at hle
    exact ⟨rows j,(le_max_right _ _).trans (hrows.id_le j),lt_of_lt_of_le
      (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self j)) hle⟩
  · intro A hA
    obtain ⟨M,hM⟩ := hzero ⟨A,hA⟩
    refine ⟨rows M,fun m hm => Set.disjoint_left.mpr ?_⟩
    rintro e ⟨j,rfl,he⟩ hAe
    have hMj : M ≤ j := by
      by_contra! hh
      exact not_lt_of_ge hm (hrows hh)
    obtain ⟨t,htP,htEq,htCard⟩ := finite_map_preimage (emb (last j)) he.1
    have htPr : t ⊆ Finset.range (last j) := by
      rw [hlast]
      exact htP.trans (hPr _ _)
    have hnt : last j ∉ t := fun h => Nat.lt_irrefl _ (Finset.mem_range.mp (htPr h))
    have htc : (insert (last j) t).card = r+1 := by
      rw [Finset.card_insert_of_notMem hnt,htCard,he.2]
    have hlastZ : last j ∈ Z := by rw [hlast]; exact hnZ _ _
    have htZ : (↑(insert (last j) t) : Set ℕ) ⊆ Z := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hlastZ
      · exact (hP j (ar j) x (htP hx)).1
    have htM : ∀ x ∈ insert (last j) t, M ≤ x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hMj.trans (hlastStrict.id_le j)
      · exact hMj.trans (hP j (ar j) x (htP hx)).2
    have hcol := hM _ htc htZ htM
    rw [hc_eval ⟨A,hA⟩ t (last j) htPr,htEq] at hcol
    change e ∈ A (idx (last j)) at hAe
    simp [hAe] at hcol

end Formalizations.MeetingMAD