import Formalizations.MeetingMADNegative.RichMinimum

/-!
# Fixed-arity slalom from actual selective Ramsey thinning

The local width bound is exponential in the coordinate (rather than
linear). This is enough for the Laver property after finite-coordinate
block recoding, and makes the exact finite-pfx proof particularly
transparent. All original literal packets retain their anchor budget.
-/
namespace Formalizations.MeetingMADNegative
open Filter

theorem selective_finset_ramsey (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {α : Type*} [Finite α] (k : ℕ) (c : Finset ℕ → α) :
    ∃ H : Set ℕ, H ∈ U ∧ ∃ v : α, ∀ P : Finset ℕ,
      P.card = k → (∀ x ∈ P, x ∈ H) → c P = v := by
  obtain ⟨H,hH,v,hh⟩ := selective_list_ramsey U hu hs k
    (fun l => c l.toFinset)
  refine ⟨H,hH,v,?_⟩
  intro P hP hm
  have ht := hh (P.sort (· ≤ ·)) P.sortedLT_sort.pairwise
    (by simpa using hP) (fun x hx => hm x (by simpa using hx))
  simpa using ht

/-- Local slalom on every fixed-size base of one actual common selective
carrier, for arbitrary finite coordinate ranges and arbitrary values. -/
theorem selective_base_slalom (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {Y : Set ℕ} (hy : Y ∈ U) (k : ℕ)
    (b : ℕ → ℕ) (c : Finset ℕ → ∀ j, Fin (b j+1)) :
    ∃ H : Set ℕ, H ∈ U ∧ H ⊆ Y ∧
      ∃ Z : ∀ j, Finset (Fin (b j+1)),
        (∀ j, (Z j).card ≤ 2^(j+1)) ∧
        ∀ P : Finset ℕ, P.card = k → (∀ x ∈ P, x ∈ H) → ∀ j, c P j ∈ Z j := by
  classical
  have hall : ∀ (A : Finset ℕ) (j : ℕ), ∃ H : Set ℕ, H ∈ U ∧
      ∃ v : Fin (b j+1), ∀ P : Finset ℕ, P.card = k-A.card →
        (∀ x ∈ P, x ∈ H) → c (A∪P) j = v := by
    intro A j
    exact selective_finset_ramsey U hu hs (k-A.card) (fun P => c (A∪P) j)
  choose H₀ hH₀ v hv using hall
  let J (L : ℕ) := (Finset.range (L+1)).powerset.product (Finset.range (L+1))
  let D (L : ℕ) : Set ℕ := ⋂ p ∈ (↑(J L) : Set (Finset ℕ × ℕ)), H₀ p.1 p.2
  have hD (L : ℕ) : D L ∈ U := by
    unfold D
    exact (Filter.biInter_mem (J L).finite_toSet).mpr (fun p _ => hH₀ p.1 p.2)
  obtain ⟨H,hH,hsub,hdiag⟩ := selective_diagonal U hu hs hy D hD
  have hInf : H.Infinite := Set.infinite_iff_exists_gt.mpr (carrier_tail_nonempty U hu hH)
  let _ : Infinite H := hInf.to_subtype
  let e := Nat.Subtype.orderIsoOfNat H
  have hmono : StrictMono (fun n : ℕ => (e n).val) :=
    fun i j hij => (e.strictMono hij)
  have hnum (n : ℕ) : n ≤ (e n).val := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        have hh := hmono (Nat.lt_succ_self n)
        change (e n).val < (e (n+1)).val at hh
        omega
  let pfx (n : ℕ) := (Finset.range (n+1)).image (fun i => (e i).val)
  have hcard (n : ℕ) : (pfx n).card = n+1 := by
    simp [pfx,Finset.card_image_of_injective _ hmono.injective]
  let Z (j : ℕ) : Finset (Fin (b j+1)) :=
    (pfx j).powerset.image (fun A => v A j)
  refine ⟨H,hH,hsub,Z,?_,?_⟩
  · intro j
    have hle : (Z j).card ≤ (pfx j).powerset.card := Finset.card_image_le
    exact hle.trans_eq (by rw [Finset.card_powerset,hcard])
  · intro P hP hPH j
    let A := P ∩ pfx j
    let B := P \ A
    have hA : A ⊆ P := Finset.inter_subset_left
    have hAp : A ⊆ pfx j := Finset.inter_subset_right
    have hAc : A ⊆ Finset.range ((e j).val+1) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hAp hx)
      have hij : i ≤ j := by simpa using Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hmono.monotone hij))
    have hj : j ∈ Finset.range ((e j).val+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hnum j))
    have hJ : (A,j) ∈ J (e j).val :=
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hAc,hj⟩
    have hB : ∀ x ∈ B, x ∈ H₀ A j := by
      intro x hx
      have hxp := (Finset.mem_sdiff.mp hx).1
      have hxA := (Finset.mem_sdiff.mp hx).2
      have hxH := hPH x hxp
      have hgt : (e j).val < x := by
        by_contra hnot
        obtain ⟨i,hi⟩ := e.surjective ⟨x,hxH⟩
        have hex : (e i).val = x := congrArg Subtype.val hi
        have hij : i ≤ j := by
          by_contra! hh
          have hh' := hmono hh
          change (e j).val < (e i).val at hh'
          omega
        have hxpfx : x ∈ pfx j :=
          Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),hex⟩
        exact hxA (Finset.mem_inter.mpr ⟨hxp,hxpfx⟩)
      have hdx := hdiag (e j).val (e j).property x hxH hgt
      exact Set.mem_iInter₂.mp hdx (A,j) hJ
    have hbc : B.card = k-A.card := by rw [Finset.card_sdiff_of_subset hA,hP]
    have hAB : A ∪ B = P := by
      ext x
      simp only [B,Finset.mem_union,Finset.mem_sdiff]
      constructor
      · rintro (hx | hx)
        · exact hA hx
        · exact hx.1
      · intro hx
        by_cases h : x∈A
        · exact Or.inl h
        · exact Or.inr ⟨hx,h⟩
    have he := hv A j B hbc hB
    rw [hAB] at he
    exact Finset.mem_image.mpr ⟨A,Finset.mem_powerset.mpr hAp,he.symm⟩

/-- Fold the finite-set slalom back through the actual old lift with the
same anchor count and packet values. -/
theorem selective_rich_slalom (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k r : ℕ} {S : Set (Finset ℕ)}
    (hr : MinRichAt U E k r S) (b : ℕ → ℕ)
    (c : Finset ℕ → ∀ j, Fin (b j+1)) :
    ∃ S' : Set (Finset ℕ), S' ⊆ S ∧ MinRichAt U E k r S' ∧
      ∃ Z : ∀ j, Finset (Fin (b j+1)),
        (∀ j, (Z j).card ≤ 2^(j+1)) ∧
        ∀ P ∈ S', ∀ j, c P j ∈ Z j := by
  classical
  obtain ⟨Y,A,hY,hfin,hAE,L,hL⟩ := hr.1
  let read : Finset ℕ → ∀ j, Fin (b j+1) := fun P =>
    if h : P.card = k-r ∧ ∀ x ∈ P, x ∈ Y then
      c (L.packet ⟨P.sort (· ≤ ·),P.sortedLT_sort.pairwise,by simpa using h.1,
        fun x hx => h.2 x (by simpa using hx)⟩)
    else fun j => ⟨0,Nat.zero_lt_succ _⟩
  obtain ⟨H,hH,hsub,Z,hwidth,hZ⟩ := selective_base_slalom U hu hs hY (k-r) b read
  let L' := L.restrict hsub
  let S' := Set.range L'.packet
  have hS' : S' ⊆ S := by
    rintro Q ⟨p,rfl⟩
    exact hL (p.widen hsub)
  have hsmin : MinRichAt U E k r S' :=
    ⟨⟨H,A,hH,hfin,hAE,L',fun p => ⟨p,rfl⟩⟩,
      fun j hj hjr => hr.2 j hj (hjr.mono hS')⟩
  refine ⟨S',hS',hsmin,Z,hwidth,?_⟩
  rintro Q ⟨p,rfl⟩ j
  have hpF : ∀ x ∈ p.points.toFinset, x ∈ H :=
    fun x hx => p.mem x (List.mem_toFinset.mp hx)
  have hp : p.points.toFinset.card = k-r ∧ ∀ x ∈ p.points.toFinset, x ∈ Y :=
    ⟨p.card,fun x hx => hsub (hpF x hx)⟩
  have hpSort : p.points.toFinset.sort (· ≤ ·) = p.points :=
    p.points.toFinset.sortedLT_sort.pairwise.eq_of_mem_iff p.sorted (fun x => by simp)
  have hread : read p.points.toFinset = c (L'.packet p) := by
    unfold read
    rw [dite_eq_left hp]
    have he : (⟨p.points.toFinset.sort (· ≤ ·),
        p.points.toFinset.sortedLT_sort.pairwise,by simpa using hp.1,
        fun x hx => hp.2 x (by simpa using hx)⟩ : RawBase Y (k-r)) =
        p.widen hsub := by
      cases p
      simp_all [RawBase.widen]
    rw [he]
    rfl
  have hh := hZ p.points.toFinset p.card hpF j
  rwa [hread] at hh

#print axioms selective_base_slalom
#print axioms selective_rich_slalom

end Formalizations.MeetingMADNegative


