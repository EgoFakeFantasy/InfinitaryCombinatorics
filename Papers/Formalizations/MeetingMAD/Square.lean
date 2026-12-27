import Formalizations.MeetingMAD.SquareGeometry

namespace Formalizations.MeetingMAD

open Set

theorem choose_subpools {l a b : ℕ} {pools : BoxTuple}
    (hp : PartsSizes (List.replicate l b) pools) (hab : a ≤ b) :
    ∃ U, PartsSizes (List.replicate l a) U ∧ PartsSubset U pools := by
  induction l generalizing pools with
  | zero =>
    cases pools with
    | nil => exact ⟨[],trivial,trivial⟩
    | cons X pools => exact False.elim hp
  | succ l ih =>
    cases pools with
    | nil => exact False.elim hp
    | cons X pools =>
      have hp' : X.card = b ∧ PartsSizes (List.replicate l b) pools := hp
      obtain ⟨Y,hYX,hY⟩ := Finset.exists_subset_card_eq (show a ≤ X.card by rw [hp'.1]; exact hab)
      obtain ⟨U,hU,hsub⟩ := ih hp'.2
      exact ⟨Y::U,⟨hY,hU⟩,⟨hYX,hsub⟩⟩

theorem HasBox.shrink {ks : List ℕ} {a b : ℕ} {A : Set BoxTuple}
    (h : HasBox ks b A) (hab : a ≤ b) : HasBox ks a A := by
  obtain ⟨pools,hp,hA⟩ := h
  obtain ⟨U,hU,hsub⟩ := choose_subpools hp hab
  exact ⟨U,hU,fun t ht => hA t ⟨ht.1,ht.2.trans hsub⟩⟩

/-- Every physical point in a nontrivial full box pool occurs in an
admissible tuple. This yields actual containment in a known source box. -/
theorem complete_pools_subset {l a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    {pools U : BoxTuple} (hp : PartsSizes (List.replicate l b) pools)
    (hU : U.length = l)
    (h : ∀ t, BoxMember (List.replicate l a) pools t → PartsSubset t U) :
    PartsSubset pools U := by
  induction l generalizing pools U with
  | zero =>
    cases pools with
    | nil =>
      have hU' : U = [] := List.length_eq_zero_iff.mp hU
      subst U
      exact trivial
    | cons X pools => exact False.elim hp
  | succ l ih =>
    cases pools with
    | nil => exact False.elim hp
    | cons X pools =>
      cases U with
      | nil => simp at hU
      | cons Y U =>
        have hp' : X.card = b ∧ PartsSizes (List.replicate l b) pools := hp
        obtain ⟨tail,hTailSize,hTailSub⟩ := choose_subpools hp'.2 hab
        have hXY : X ⊆ Y := by
          intro x hx
          have hers : a-1 ≤ (X.erase x).card := by
            have hcard := Finset.card_erase_add_one hx
            omega
          obtain ⟨C,hC,hCc⟩ := Finset.exists_subset_card_eq hers
          let T := insert x C
          have hn : x ∉ C := fun hh => Finset.notMem_erase _ _ (hC hh)
          have hTc : T.card = a := by
            change (insert x C).card = a
            rw [Finset.card_insert_of_notMem hn,hCc]
            omega
          have hTX : T ⊆ X := Finset.insert_subset hx (hC.trans (Finset.erase_subset _ _))
          have hsub := h (T::tail) ⟨⟨hTc,hTailSize⟩,⟨hTX,hTailSub⟩⟩
          exact hsub.1 (Finset.mem_insert_self _ _)
        obtain ⟨T,hTX,hTc⟩ := Finset.exists_subset_card_eq (show a ≤ X.card by omega)
        refine ⟨hXY,ih hp'.2 (by simpa using hU) ?_⟩
        intro t ht
        exact (h (T::t) ⟨⟨hTc,ht.1⟩,⟨hTX,ht.2⟩⟩).2

/-- The literal square carrier, with n ordered chains of n vertices each
inside the common numerical pool of size 2n. -/
def SquareDomain (n : ℕ) : Set BoxTuple :=
  { A | A.length = n ∧ ∀ X ∈ A, X.card = n ∧ X ⊆ Finset.range (2*n) }

noncomputable def prefixImage (n k : ℕ) (A : Set BoxTuple) : Set BoxTuple :=
  truncTuple k k '' (A ∩ SquareDomain n)

def HasSquare (n k : ℕ) (A : Set BoxTuple) : Prop :=
  k ≤ n ∧ HasBox (List.replicate k k) (2*k) (prefixImage n k A)

def SquareCap (A : Bank BoxTuple) (K : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, ∀ k > K, ¬HasSquare n k (A n)

def SquareSmall (A : Bank BoxTuple) : Prop := ∃ K, SquareCap A K

def SquarePositive (A : Bank BoxTuple) : Prop :=
  ∀ K N : ℕ, ∃ n ≥ N, ∃ k > K, HasSquare n k (A n)

theorem squarePositive_iff_not_small (A : Bank BoxTuple) :
    SquarePositive A ↔ ¬SquareSmall A := by
  simp only [SquarePositive,SquareSmall,SquareCap]
  push Not
  rfl

theorem HasSquare.mono {n k : ℕ} {A B : Set BoxTuple}
    (h : HasSquare n k A) (hab : A ⊆ B) : HasSquare n k B :=
  ⟨h.1,h.2.mono (Set.image_mono (Set.inter_subset_inter_left _ hab))⟩

theorem square_uniform_cap {F : Set (Bank BoxTuple)} (hF : CountablyDirected F)
    (hs : ∀ A ∈ F, SquareSmall A) :
    ∃ K, ∀ A ∈ F, SquareCap A K := by
  classical
  by_contra! h
  choose A hA hbad using h
  obtain ⟨U,hU,hup⟩ := hF A hA
  obtain ⟨K,N,hN⟩ := hs U hU
  obtain ⟨M,hM⟩ := hup K
  apply hbad K
  exact ⟨max N M,fun n hn k hk hh =>
    hN n (by omega) k hk (hh.mono (hM n (by omega)))⟩

/-- A full m-prefix witness projects to a full d-prefix box on the actual
usable pools after splitting off a later m-element reserve per chain. -/
theorem square_prefix_projection {n m d : ℕ} {R : Set BoxTuple} {pools : BoxTuple}
    (hmd : d ≤ m) (hp : PartsSizes (List.replicate m (2*m)) pools)
    (hR : CompleteBox (List.replicate m m) pools (prefixImage n m R)) :
    ∃ A B, A.length = m ∧ ReservePair m A B ∧ unionCoords A B = pools ∧
      CompleteBox (List.replicate d d) (A.take d) (prefixImage n d R) := by
  obtain ⟨A,B,hA,hres,hunion⟩ := square_reserve hp
  refine ⟨A,B,hA,hres,hunion,?_⟩
  intro t ht
  obtain ⟨hlen,hcard⟩ := (partsSizes_replicate_iff _ _ _).mp ht.1
  obtain ⟨u,hus,hup,hmatch⟩ := reserve_extend hres hmd hcard (by rw [hlen]; exact ht.2)
  have huM : BoxMember (List.replicate m m) pools u := by rw [hA] at hus; rw [← hunion]; exact ⟨hus,hup⟩
  obtain ⟨leaf,hleaf,he⟩ := hR u huM
  have hprefix : PrefixMatch u leaf := by
    rw [← he]
    apply truncTuple_match
    · exact le_trans (show m ≤ n from by
        obtain ⟨huLen,_⟩ := (partsSizes_replicate_iff m m u).mp huM.1
        rw [← he,truncTuple,List.length_map,List.length_take,hleaf.2.1] at huLen
        omega) (by rw [hleaf.2.1])
    · intro X hX
      have hcard := (hleaf.2.2 X (List.mem_of_mem_take hX)).1
      have hlenU := huM.1.length_eq
      rw [← he,truncTuple,List.length_map,List.length_take,hleaf.2.1] at hlenU
      simp only [List.length_replicate] at hlenU
      omega
  exact ⟨leaf,hleaf,truncTuple_eq_of_sizes_match ht.1 (hmatch.trans hprefix)⟩

theorem squarePositive_projection (R : Bank BoxTuple) (h : SquarePositive R) (d : ℕ) :
    BoxPositive (List.replicate d d) (fun n => prefixImage n d (R n)) := by
  intro K N
  obtain ⟨n,hn,m,hm,hmSquare⟩ := h (max K d) N
  obtain ⟨pools,hp,hR⟩ := hmSquare.2
  have hp' : PartsSizes (List.replicate m (2*m)) pools := by
    simpa only [List.length_replicate] using hp
  obtain ⟨A,B,hA,hres,hunion,hproj⟩ :=
    square_prefix_projection (show d ≤ m by omega) hp' hR
  have hsz : PartsSizes (List.replicate m m) A := by
    have hsz := hres.usable_size
    rwa [hA] at hsz
  refine ⟨n,hn,m,by omega,A.take d,?_,hproj⟩
  simpa only [List.length_replicate] using partsSizes_take hsz (show d ≤ m by omega)

theorem squareSmall_projection {A : Bank BoxTuple} {d K : ℕ}
    (h : SquareCap A K) (hd : K < d) :
    BoxSmall (List.replicate d d) (fun n => prefixImage n d (A n)) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨2*d-1,max N d,fun n hn k hk hb => ?_⟩
  apply hN n (by omega) d hd
  exact ⟨by omega,hb.shrink (by omega)⟩

theorem prefixImage_union (n d : ℕ) (A B : Set BoxTuple) :
    prefixImage n d (A ∪ B) = prefixImage n d A ∪ prefixImage n d B := by
  unfold prefixImage
  rw [Set.union_inter_distrib_right,Set.image_union]

/-- The square source is closed under finite unions of rank-bounded sets.
This follows by finite-product projection at the first forbidden depth. -/
theorem squareSmall_union {A B : Bank BoxTuple} (hA : SquareSmall A) (hB : SquareSmall B) :
    SquareSmall (fun n => A n ∪ B n) := by
  obtain ⟨KA,hA⟩ := hA
  obtain ⟨KB,hB⟩ := hB
  let d := max KA KB + 1
  have hPA := squareSmall_projection hA (d := d) (by dsimp [d]; omega)
  have hPB := squareSmall_projection hB (d := d) (by dsimp [d]; omega)
  have hP := boxSmall_union _ _ _ hPA hPB
  by_contra hnot
  have hpos := squarePositive_projection _ ((squarePositive_iff_not_small _).2 hnot) d
  have he : (fun n => prefixImage n d (A n ∪ B n)) =
      (fun n => prefixImage n d (A n) ∪ prefixImage n d (B n)) := by
    funext n
    exact prefixImage_union n d (A n) (B n)
  rw [he] at hpos
  exact (boxPositive_iff_not_small _ _).1 hpos hP

theorem prefixImage_match {n m : ℕ} {R : Set BoxTuple} {u : BoxTuple}
    (hu : PartsSizes (List.replicate m m) u) (hmn : m ≤ n)
    (h : u ∈ prefixImage n m R) :
    ∃ leaf ∈ R ∩ SquareDomain n, PrefixMatch u leaf := by
  obtain ⟨leaf,hleaf,rfl⟩ := h
  refine ⟨leaf,hleaf,truncTuple_match ?_ ?_⟩
  · rwa [hleaf.2.1]
  · intro X hX
    rw [(hleaf.2.2 X (List.mem_of_mem_take hX)).1]
    exact hmn

theorem take_length_append {α : Type*} (A B : List α) :
    (A ++ B).take A.length = A := by
  induction A <;> simp_all

/-- Complete the first d selected pools to an actual h-level pool tuple.
The first d pools are kept inside the selected box; subsequent pools are
drawn from the unused physical usable pools. -/
theorem selected_level_pools {d h m b : ℕ} {A p : BoxTuple}
    (hda : d ≤ h) (hmb : 2*h ≤ m) (hbh : 2*h ≤ b)
    (hA : PartsSizes (List.replicate m m) A)
    (hp : PartsSizes (List.replicate d b) p) (hsub : PartsSubset p (A.take d)) :
    ∃ Q, PartsSizes (List.replicate h (2*h)) Q ∧
      PartsSubset Q (A.take h) ∧ PartsSubset (Q.take d) p := by
  obtain ⟨p',hp',hpp⟩ := choose_subpools hp hbh
  obtain ⟨hlenA,hcardsA⟩ := (partsSizes_replicate_iff _ _ _).mp hA
  obtain ⟨hlenp,hcardp⟩ := (partsSizes_replicate_iff _ _ _).mp hp'
  let rest := (A.take h).drop d
  have hrest : PartsSizes (List.replicate (h-d) m) rest := by
    apply (partsSizes_replicate_iff _ _ _).mpr
    refine ⟨by simp [rest,List.length_take,hlenA,min_eq_left (show h ≤ m by omega)],?_⟩
    intro X hX
    exact hcardsA X (List.mem_of_mem_take (List.mem_of_mem_drop hX))
  obtain ⟨rest',hrs,hrsub⟩ := choose_subpools hrest hmb
  obtain ⟨hlenR,hcardR⟩ := (partsSizes_replicate_iff _ _ _).mp hrs
  let Q := p' ++ rest'
  refine ⟨Q,?_,?_,?_⟩
  · apply (partsSizes_replicate_iff _ _ _).mpr
    refine ⟨by simp [Q,hlenp,hlenR]; omega,?_⟩
    intro X hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hcardp X hx
    · exact hcardR X hx
  · have he : A.take h = A.take d ++ rest := by
      have hh := List.take_append_drop d (A.take h)
      rw [List.take_take,min_eq_left hda] at hh
      exact hh.symm
    rw [he]
    exact (hpp.trans hsub).append hrsub
  · change PartsSubset ((p' ++ rest').take d) p
    rw [← hlenp,take_length_append]
    exact hpp

/-- The decisive diagonal reserve lift: a selected complete fixed-depth
prefix box of sufficient width gives a true higher square-level witness,
using only actual leaves in the original raw. -/
theorem selected_square_lift {n m d h b : ℕ} (hd : 0 < d) (hdh : d ≤ h)
    (hhm : 2*h ≤ m) (hmn : m ≤ n) (hhb : 2*h ≤ b)
    {R T : Set BoxTuple} {pools A B p : BoxTuple}
    (hA : A.length = m) (hres : ReservePair m A B)
    (hunion : unionCoords A B = pools)
    (hR : CompleteBox (List.replicate m m) pools (prefixImage n m R))
    (hp : PartsSizes (List.replicate d b) p)
    (hT : CompleteBox (List.replicate d d) p T)
    (hTsub : ∀ t ∈ T, BoxMember (List.replicate d d) (A.take d) t) :
    HasSquare n h {leaf ∈ R ∩ SquareDomain n | truncTuple d d leaf ∈ T} := by
  have hlen : (A.take d).length = d := by
    simp [List.length_take,hA,min_eq_left (show d ≤ m by omega)]
  have hpsub : PartsSubset p (A.take d) :=
    complete_pools_subset hd (show d ≤ b by omega) hp hlen (fun t ht => (hTsub t (hT t ht)).2)
  have hAsz : PartsSizes (List.replicate m m) A := by
    have hsz := hres.usable_size
    rwa [hA] at hsz
  obtain ⟨Q,hQ,hQsub,hQp⟩ := selected_level_pools hdh hhm hhb hAsz hp hpsub
  refine ⟨by omega,Q,by simpa only [List.length_replicate] using hQ,?_⟩
  intro t ht
  obtain ⟨htlen,htcard⟩ := (partsSizes_replicate_iff _ _ _).mp ht.1
  obtain ⟨u,hus,hup,hmatch⟩ := reserve_extend hres (show h ≤ m by omega)
    htcard (by rw [htlen]; exact ht.2.trans hQsub)
  have huM : BoxMember (List.replicate m m) pools u := by
    rw [hA] at hus
    rw [← hunion]
    exact ⟨hus,hup⟩
  obtain ⟨leaf,hleaf,huleaf⟩ := prefixImage_match huM.1 hmn (hR u huM)
  let q := truncTuple d d t
  have hqs : PartsSizes (List.replicate d d) q :=
    truncTuple_size (by rw [htlen]; exact hdh)
      (fun X hx => by rw [htcard X (List.mem_of_mem_take hx)]; exact hdh)
  have hqsub : PartsSubset q p :=
    (truncTuple_subset d d t).trans ((ht.2.take d).trans hQp)
  have hqT := hT q ⟨hqs,hqsub⟩
  have hqt : PrefixMatch q t :=
    truncTuple_match (by rw [htlen]; exact hdh)
      (fun X hx => by rw [htcard X (List.mem_of_mem_take hx)]; exact hdh)
  have htleaf := hmatch.trans huleaf
  have hqleaf := truncTuple_eq_of_sizes_match hqs (hqt.trans htleaf)
  have htrunc := truncTuple_eq_of_sizes_match ht.1 htleaf
  exact ⟨leaf,⟨⟨hleaf,by rw [hqleaf]; exact hqT⟩,hleaf.2⟩,htrunc⟩

/-- Cardinal-free hereditary CDE for the diagonal square source U□.
The projected fixed-depth box family consists of actual old sets, and
the selected prefix box is lifted by retaining all compatible old raw
leaves, not by manufacturing a new leaf. -/
theorem square_robust_directed_escape (R : Bank BoxTuple) (hR : SquarePositive R)
    (F : Set (Bank BoxTuple)) (hF : CountablyDirected F) (hs : ∀ A ∈ F, SquareSmall A) :
    ∃ S, (∀ n, S n ⊆ R n ∩ SquareDomain n) ∧ SquarePositive S ∧
      ∀ A ∈ F, TailDisjoint S A := by
  classical
  obtain ⟨M,hM⟩ := square_uniform_cap hF hs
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
  obtain ⟨T,hT,hTpos,hTdis⟩ := mixed_box_robust_directed_escape _ hsig P hP
    (ψ '' F) (directed_image_between hF ψ hmono) hsmall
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

theorem PartsSubset.replicate_mem {l : ℕ} {A : BoxTuple} {V : Finset ℕ}
    (h : PartsSubset A (List.replicate l V)) : ∀ X ∈ A, X ⊆ V := by
  induction l generalizing A with
  | zero =>
    cases A with
    | nil => simp
    | cons X A => exact False.elim h
  | succ l ih =>
    cases A with
    | nil => exact False.elim h
    | cons X A =>
      intro Y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact ih h.2 Y hy

theorem InitialPart.refl (A : Finset ℕ) : InitialPart A A :=
  ⟨Finset.Subset.refl _,fun x hx y hy => ((Finset.mem_sdiff.mp hy).2
    (Finset.mem_sdiff.mp hy).1).elim⟩

theorem PrefixMatch.refl (A : BoxTuple) : PrefixMatch A A := by
  induction A with
  | nil => trivial
  | cons X A ih => exact ⟨InitialPart.refl X,ih⟩

/-- Every whole physical square block has its top-level witness. -/
theorem full_square_level (n : ℕ) : HasSquare n n (SquareDomain n) := by
  let pools := List.replicate n (Finset.range (2*n))
  refine ⟨le_rfl,pools,?_,?_⟩
  · simp only [List.length_replicate]
    exact (partsSizes_replicate_iff _ _ _).mpr
      ⟨by simp [pools],fun X hx => by
        have he : X = Finset.range (2*n) := List.eq_of_mem_replicate hx
        simp [he]⟩
  · intro t ht
    obtain ⟨hlen,hcard⟩ := (partsSizes_replicate_iff _ _ _).mp ht.1
    have hlegal : t ∈ SquareDomain n :=
      ⟨hlen,fun X hx => ⟨hcard X hx,ht.2.replicate_mem X hx⟩⟩
    exact ⟨t,⟨hlegal,hlegal⟩,truncTuple_eq_of_sizes_match ht.1 (PrefixMatch.refl t)⟩

theorem square_domain_positive : SquarePositive SquareDomain := by
  intro K N
  let n := max (K+1) N
  exact ⟨n,le_max_right _ _,n,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
    full_square_level n⟩

/-- A single legal leaf per row cannot witness any positive square level. -/
theorem single_leaf_no_square {n k : ℕ} (hk : 0 < k) {R : Set BoxTuple}
    (hsingle : ∀ a b, a ∈ R ∩ SquareDomain n → b ∈ R ∩ SquareDomain n → a = b) :
    ¬HasSquare n k R := by
  intro h
  obtain ⟨pools,hp,hbox⟩ := h.2
  have hp' : PartsSizes (List.replicate k (2*k)) pools := by
    simpa only [List.length_replicate] using hp
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  cases pools with
  | nil => exact False.elim hp'
  | cons X pools =>
    have hp'' : X.card = 2*(l+1) ∧ PartsSizes (List.replicate l (2*(l+1))) pools := hp'
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    have hcard := Finset.card_erase_add_one hx
    obtain ⟨Y,hY,hYc⟩ := Finset.exists_subset_card_eq (show l+1 ≤ (X.erase x).card by omega)
    obtain ⟨Z,hZ,hZc⟩ := Finset.exists_subset_card_eq (show l ≤ (X.erase x).card by omega)
    let W := insert x Z
    have hxZ : x ∉ Z := fun hh => Finset.notMem_erase _ _ (hZ hh)
    have hWc : W.card = l+1 := by
      change (insert x Z).card = l+1
      rw [Finset.card_insert_of_notMem hxZ,hZc]
    have hWX : W ⊆ X := Finset.insert_subset hx (hZ.trans (Finset.erase_subset _ _))
    have hYX : Y ⊆ X := hY.trans (Finset.erase_subset _ _)
    obtain ⟨tail,htail,hsub⟩ := choose_subpools hp''.2 (show l+1 ≤ 2*(l+1) by omega)
    obtain ⟨a,ha,hea⟩ := hbox (Y::tail) ⟨⟨hYc,htail⟩,⟨hYX,hsub⟩⟩
    obtain ⟨b,hb,heb⟩ := hbox (W::tail) ⟨⟨hWc,htail⟩,⟨hWX,hsub⟩⟩
    have hab := hsingle a b ha hb
    have he : Y::tail = W::tail := hea.symm.trans (hab ▸ heb)
    have hYW : Y = W := (List.cons.inj he).1
    exact Finset.notMem_erase _ _ (hY (hYW ▸ Finset.mem_insert_self x Z))

theorem square_single_leaf_small (R : Bank BoxTuple)
    (h : ∃ N, ∀ n ≥ N, ∀ a b, a ∈ R n ∩ SquareDomain n →
        b ∈ R n ∩ SquareDomain n → a = b) : SquareSmall R := by
  obtain ⟨N,hN⟩ := h
  exact ⟨0,N,fun n hn k hk => single_leaf_no_square hk (hN n hn)⟩

end Formalizations.MeetingMAD