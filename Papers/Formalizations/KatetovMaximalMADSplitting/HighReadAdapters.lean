import Formalizations.KatetovMaximalMADSplitting.HighBranchRead

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal Invariants

variable {E : SIndex → Set ℕ} (a : Stage E)
variable (K : HighConditions a.family E)

private theorem adapter_prefix_small (l : Label) (hl : #l.dom < boundingNumber) :
    #{k : Label | l.Extends k} < boundingNumber := by
  apply (mk_le_of_injective l.prefixCode_injective).trans_lt
  simpa only [mk_option] using add_one_lt_of_lt aleph0_lt_boundingNumber.le hl

def HighRead.PrimitiveReq (n : HighRead a K) : Set (a.P × a.P) :=
  {t | t.1 ∈ n.W ∧ ∃ l, (t.2.val,l) ∈ a.primitive ∧ (n.label t.1).Extends l}

def HighRead.DeleteReq (n : HighRead a K) : Set (a.P × Set ℕ) :=
  {t | t.1 ∈ n.W ∧ ∃ l, (t.2,l) ∈ a.small ∧ (n.label t.1).Extends l}

theorem HighRead.primitiveReq_small (hbs : boundingNumber = R0.splittingNumber)
    (n : HighRead a K) : #(n.PrimitiveReq a K) < boundingNumber := by
  classical
  let U (q : n.W) := ⋃ l : {l : Label | (n.label q.val).Extends l},
    {h : a.P | (h.val,l.val) ∈ a.primitive}
  have hU (q : n.W) : #(U q) < boundingNumber := by
    apply (card_iUnion_lt_iff_forall_of_isRegular boundingNumber_regular
      (adapter_prefix_small _ (n.labelSmall q.val))).mpr
    intro l
    let f : {h : a.P | (h.val,l.val) ∈ a.primitive} →
        {h : MapClass | (h,l.val) ∈ a.primitive} := fun h => ⟨h.val.val,h.property⟩
    have hin : Function.Injective f := fun p q h => Subtype.ext (Subtype.ext (congrArg (fun z : {h : MapClass | (h,l.val) ∈ a.primitive} => z.val) h))
    exact (mk_le_of_injective hin).trans_lt (hbs ▸ a.primitive_count l.val)
  have hsm : #(⋃ q : n.W, (fun h : a.P => (q.val,h)) '' U q) < boundingNumber :=
    (card_iUnion_lt_iff_forall_of_isRegular boundingNumber_regular n.Wsmall).mpr
      (fun q => mk_image_le.trans_lt (hU q))
  apply (mk_le_mk_of_subset ?_).trans_lt hsm
  rintro ⟨q,h⟩ ⟨hq,l,hl,he⟩
  exact mem_iUnion.mpr ⟨⟨q,hq⟩,h,mem_iUnion.mpr ⟨⟨l,he⟩,hl⟩,rfl⟩

theorem HighRead.deleteReq_small (hbs : boundingNumber = R0.splittingNumber)
    (n : HighRead a K) : #(n.DeleteReq a K) < boundingNumber := by
  classical
  let U (q : n.W) := ⋃ l : {l : Label | (n.label q.val).Extends l},
    {C : Set ℕ | (C,l.val) ∈ a.small}
  have hU (q : n.W) : #(U q) < boundingNumber := by
    apply (card_iUnion_lt_iff_forall_of_isRegular boundingNumber_regular
      (adapter_prefix_small _ (n.labelSmall q.val))).mpr
    exact fun l => hbs ▸ a.small_count l.val
  have hsm : #(⋃ q : n.W, (fun C : Set ℕ => (q.val,C)) '' U q) < boundingNumber :=
    (card_iUnion_lt_iff_forall_of_isRegular boundingNumber_regular n.Wsmall).mpr
      (fun q => mk_image_le.trans_lt (hU q))
  apply (mk_le_mk_of_subset ?_).trans_lt hsm
  rintro ⟨q,C⟩ ⟨hq,l,hl,he⟩
  exact mem_iUnion.mpr ⟨⟨q,hq⟩,C,mem_iUnion.mpr ⟨⟨l,he⟩,hl⟩,rfl⟩



theorem Stage.highRawBranchRead_exists (hbs : boundingNumber = R0.splittingNumber)
    (hE : WholeBlockBank E) (ha : a.Small) (D : Set ℕ) (hD : ¬ InIdeal a.family D) :
    ∃ b : BranchRead a (generatedIdeal a.family), ∀ n, b.mask n ⊆ D := by
  classical
  let K := rawHighConditions (reducedFamily_ad a.M a.seedInd) hbs.le E hE
  obtain ⟨b,hb⟩ := a.highRead_exists K hbs ha ⟨D,hD⟩
  let I := b.PrimitiveReq a K
  let J := b.DeleteReq a K
  let R := range (fun q : b.W => range (a.M.repr q.val))
  let B := ⋃ q : b.W, range (fun i : (b.label q.val).dom =>
    a.M.repr q.val '' side (E i.val) ((b.label q.val).bit i))
  let P := range (fun r : I => a.M.repr r.val.1 '' range (a.M.repr r.val.2))
  let N := compl '' P
  let L := range (fun r : J => (a.M.repr r.val.1 '' r.val.2)ᶜ)
  let U := R ∪ B ∪ P ∪ N ∪ L
  have hR : #R < boundingNumber := mk_range_le.trans_lt b.Wsmall
  have hB : #B < boundingNumber := (card_iUnion_lt_iff_forall_of_isRegular
    boundingNumber_regular b.Wsmall).mpr (fun q => mk_range_le.trans_lt (b.labelSmall q.val))
  have hP : #P < boundingNumber := mk_range_le.trans_lt (b.primitiveReq_small a K hbs)
  have hN : #N < boundingNumber := mk_image_le.trans_lt hP
  have hL : #L < boundingNumber := mk_range_le.trans_lt (b.deleteReq_small a K hbs)
  have hU : #U < boundingNumber := by
    have h₁ : #(R ∪ B : Set (Set ℕ)) < boundingNumber := (mk_union_le _ _).trans_lt
      (add_lt_of_lt aleph0_lt_boundingNumber.le hR hB)
    have h₂ : #(R ∪ B ∪ P : Set (Set ℕ)) < boundingNumber := (mk_union_le _ _).trans_lt
      (add_lt_of_lt aleph0_lt_boundingNumber.le h₁ hP)
    have h₃ : #(R ∪ B ∪ P ∪ N : Set (Set ℕ)) < boundingNumber := (mk_union_le _ _).trans_lt
      (add_lt_of_lt aleph0_lt_boundingNumber.le h₂ hN)
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_lt_boundingNumber.le h₃ hL)
  let X (n : ℕ) := (b.condition n).val
  have cut (U : Set ℕ) (n : ℕ) : ∃ m : ℕ, AlmostSubset (X n) U →
      ∀ x ∈ X n \ U, x ≤ m := by
    by_cases h : AlmostSubset (X n) U
    · obtain ⟨m,hm⟩ := h.bddAbove
      exact ⟨m,fun _ _ hx => hm hx⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose c hc using cut
  obtain ⟨g,hg⟩ := bounding_of_card_lt hU (fun u n => c u.val n)
  let mask (n : ℕ) := X n \ {x | x ≤ g n}
  have serve (V : Set ℕ) (hV : V ∈ U)
      (h : ∃ N, ∀ n ≥ N, AlmostSubset (X n) V) : ∃ N, ∀ n ≥ N, mask n ⊆ V := by
    obtain ⟨N,hN⟩ := h
    obtain ⟨M,hM⟩ := hg ⟨V,hV⟩
    refine ⟨max N M,fun n hn x hx => ?_⟩
    by_contra he
    exact hx.2 ((hc V n (hN n ((le_max_left _ _).trans hn)) x ⟨hx.1,he⟩).trans
      (hM n ((le_max_right _ _).trans hn)))
  refine ⟨⟨mask,fun n => positive_diff (b.condition n).property
    (inIdeal_of_finite _ (finite_le_nat _)),b.W,b.Wsmall.trans_eq hbs,b.one_mem,b.label,b.fresh,?_,?_,?_,?_⟩,?_⟩
  · intro q hq
    exact serve _ (Or.inl (Or.inl (Or.inl (Or.inl (mem_range_self (⟨q,hq⟩ : b.W)))))) (b.range_tail q hq)
  · intro q hq i
    exact serve _ (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨q,hq⟩,mem_range_self i⟩))))) (b.bit_tail q hq i)
  · intro q hq p l hl he
    let r : I := ⟨(q,p),hq,l,hl,he⟩
    obtain ⟨N₀,hn|⟨hp,hs⟩⟩ := b.primitive_tail q hq p l hl he
    · obtain ⟨M,hM⟩ := serve _ (Or.inl (Or.inr ⟨_,mem_range_self r,rfl⟩)) ⟨N₀,hn⟩
      exact ⟨M,Or.inl hM⟩
    · obtain ⟨M,hM⟩ := serve _ (Or.inl (Or.inl (Or.inr (mem_range_self r)))) ⟨N₀,hs⟩
      exact ⟨M,Or.inr ⟨hp,hM⟩⟩
  · intro q hq C l hl he
    let r : J := ⟨(q,C),hq,l,hl,he⟩
    exact serve _ (Or.inr (mem_range_self r)) (b.delete_tail q hq C l hl he)
  · intro n
    exact (show mask n ⊆ X n from diff_subset).trans (hb n)

/-- Row conditions carry original indices; each row is already trimmed
above its index, so finite changes to a target never affect late rows. -/
structure HighRowCondition (A : Set (Set ℕ)) where
  rows : ℕ → Set ℕ
  support : {n | ¬ InIdeal A (rows n)}.Infinite
  trimmed : ∀ n, rows n ⊆ {x | n < x}

private noncomputable def placeRows (k : ℕ ↪ ℕ) (Y : ℕ → Set ℕ) (n : ℕ) : Set ℕ := by
  classical
  exact if h : n ∈ range k then Y h.choose else ∅

private theorem placeRows_at (k : ℕ ↪ ℕ) (Y : ℕ → Set ℕ) (i : ℕ) :
    placeRows k Y (k i) = Y i := by
  classical
  have h : k i ∈ range k := mem_range_self i
  simp only [placeRows,dif_pos h]
  rw [show h.choose = i from k.injective h.choose_spec]

private theorem placeRows_off (k : ℕ ↪ ℕ) (Y : ℕ → Set ℕ) {i : ℕ}
    (h : i ∉ range k) : placeRows k Y i = ∅ := by
  classical
  simp [placeRows,h]

private theorem placeRows_subset (k : ℕ ↪ ℕ) (Y X : ℕ → Set ℕ)
    (h : ∀ i, Y i ⊆ X (k i)) : ∀ n, placeRows k Y n ⊆ X n := by
  intro n
  by_cases he : n ∈ range k
  · obtain ⟨i,rfl⟩ := he
    rw [placeRows_at]
    exact h i
  · rw [placeRows_off _ _ he]; exact empty_subset _

private theorem placeRows_support {A : Set (Set ℕ)} (k : ℕ ↪ ℕ) (Y : ℕ → Set ℕ)
    (h : ∀ i, ¬ InIdeal A (Y i)) :
    {n | ¬ InIdeal A (placeRows k Y n)}.Infinite := by
  apply (infinite_range_of_injective k.injective).mono
  rintro _ ⟨i,rfl⟩
  simpa [placeRows_at] using h i

private theorem placeRows_eventual (k : ℕ ↪ ℕ) (Y : ℕ → Set ℕ) (U : Set ℕ)
    (h : ∃ N, ∀ i ≥ N, Y i ⊆ U) :
    ∃ N, ∀ n ≥ N, placeRows k Y n ⊆ U := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := ((finite_lt_nat N).image k).bddAbove
  refine ⟨M+1,fun n hn => ?_⟩
  by_cases h : n ∈ range k
  · obtain ⟨i,rfl⟩ := h
    rw [placeRows_at]
    apply hN
    by_contra! he
    have h' := hM ⟨i,he,rfl⟩
    omega
  · rw [placeRows_off _ _ h]; exact empty_subset _

private theorem along_embedding_eventual (k : ℕ ↪ ℕ) (T : ℕ → Prop)
    (h : ∃ N, ∀ n ≥ N, T n) : ∃ N, ∀ i ≥ N, T (k i) := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := ((finite_lt_nat N).preimage k.injective.injOn).bddAbove
  exact ⟨M+1,fun i hi => hN _ (le_of_not_gt fun he => (show ¬ i ≤ M by omega) (hM he))⟩

noncomputable def rowHighConditions {A : Set (Set ℕ)} (ha : ADFamily A)
    (hbs : boundingNumber ≤ R0.splittingNumber)
    (escape : ∀ X : Set ℕ, ¬ InIdeal A X → ∃ B ⊆ X, B.Infinite ∧ B ∈ Orthogonal A)
    (E : SIndex → Set ℕ) (hE : WholeBlockBank E) : HighConditions A E where
  C := HighRowCondition A
  below := fun c d => ∀ n, c.rows n ⊆ d.rows n
  refl := fun _ _ => Subset.rfl
  trans := fun h h' n => (h n).trans (h' n)
  sat := fun c U => ∃ N, ∀ n ≥ N, c.rows n ⊆ U
  sat_persist := fun h ⟨N,hN⟩ => ⟨N,fun n hn => (h n).trans (hN n hn)⟩
  sat_almost := by
    intro c U V h h'
    obtain ⟨N,hN⟩ := h
    obtain ⟨M,hM⟩ := h'.bddAbove
    refine ⟨max N M,fun n hn x hx => ?_⟩
    by_contra he
    have hle := hM ⟨hN n ((le_max_left _ _).trans hn) hx,he⟩
    have hlt := c.trimmed n hx
    exact (not_lt_of_ge (hle.trans ((le_max_right _ _).trans hn))) hlt
  sat_inter := fun ⟨N,hN⟩ ⟨M,hM⟩ => ⟨max N M,fun n hn => subset_inter
    (hN n ((le_max_left _ _).trans hn)) (hM n ((le_max_right _ _).trans hn))⟩
  sat_univ := fun _ => ⟨0,fun _ _ => subset_univ _⟩
  sat_disjoint := by
    intro c U V hU hV hd
    obtain ⟨N,hN⟩ := hU
    obtain ⟨M,hM⟩ := hV
    obtain ⟨n,hn,hn'⟩ := infinite_tail_point c.support (max N M)
    apply hn
    apply inIdeal_of_finite A
    apply finite_empty.subset
    intro x hx
    exact Set.disjoint_left.mp hd (hN n ((le_max_left _ _).trans hn') hx)
      (hM n ((le_max_right _ _).trans hn') hx)
  refine := by
    intro ι υ hi hu c T F hF
    obtain ⟨k,Y,hY,⟨v,hv⟩,hf⟩ := small_refine_rows hbs hi hu ha c.rows c.support T F hF
    let d := placeRows k Y
    have hsub := placeRows_subset k Y c.rows (fun i => (hY i).1)
    refine ⟨⟨d,placeRows_support k Y (fun i => (hY i).2),fun n => (hsub n).trans (c.trimmed n)⟩,hsub,
      ⟨v,fun i => placeRows_eventual k Y _ (hv i)⟩,fun j => ?_⟩
    obtain ⟨N,hN⟩ := hf j
    apply placeRows_eventual k Y (F j)ᶜ ⟨N,fun i hi x hx => ?_⟩
    intro he
    have hmem : x ∈ Y i ∩ F j := ⟨hx,he⟩
    rw [hN i hi] at hmem
    exact hmem
  split := by
    classical
    intro ι hc Q hQ D hD
    let k (j : Bool) : ℕ ↪ ℕ :=
      ⟨fun i => ((D j).support.natEmbedding _ i).val,
        Subtype.val_injective.comp ((D j).support.natEmbedding _).injective⟩
    let Z (j : Bool) (i : ℕ) := (D j).rows (k j i)
    have hZ (j : Bool) (i : ℕ) : ¬ InIdeal A (Z j i) :=
      ((D j).support.natEmbedding _ i).property
    have hact (q : ι) (j : Bool) : ∃ N, ∀ i ≥ N, AlmostSubset (Z j i) (range (Q q)) := by
      obtain ⟨N,hN⟩ := along_embedding_eventual (k j)
        (fun n => (D j).rows n ⊆ range (Q q)) (hD q j)
      exact ⟨N,fun i hi => almostSubset_of_subset (hN i hi)⟩
    obtain ⟨e,B,hB,hs⟩ := simultaneous_row_split hc escape E hE Q hQ Z hZ hact
    have hsub (j : Bool) := placeRows_subset (k j) (B j) (D j).rows (fun i => (hB j i).1)
    refine ⟨e,fun j => ⟨placeRows (k j) (B j),placeRows_support _ _ (fun i => (hB j i).2),
      fun n => (hsub j n).trans ((D j).trimmed n)⟩,hsub,
      fun q j => placeRows_eventual (k j) (B j) _ (hs q j)⟩

/-- The selected original row indices are strictly increasing. All read
requirements become literal inclusions of the whole selected rows. -/
theorem Stage.highRowBranchRead_exists (hbs : boundingNumber = R0.splittingNumber)
    (hE : WholeBlockBank E) (ha : a.Small)
    (escape : ∀ X : Set ℕ, ¬ InIdeal a.family X → ∃ B ⊆ X, B.Infinite ∧ B ∈ Orthogonal a.family)
    (D : ℕ → Set ℕ) (hD : {n | ¬ InIdeal a.family (D n)}.Infinite) :
    ∃ (b : BranchRead a (generatedIdeal a.family)) (idx : ℕ → ℕ),
      StrictMono idx ∧ ∀ n, b.mask n ⊆ D (idx n) := by
  classical
  let K := rowHighConditions (reducedFamily_ad a.M a.seedInd) hbs.le escape E hE
  let r : HighRowCondition a.family := ⟨fun n => D n \ {x | x ≤ n},
    hD.mono (fun n hn => positive_diff hn (inIdeal_of_finite _ (finite_le_nat n))),
    fun n x hx => show n < x from lt_of_not_ge hx.2⟩
  obtain ⟨b,hb⟩ := a.highRead_exists K hbs ha r
  let I := b.PrimitiveReq a K
  let J := b.DeleteReq a K
  let R := range (fun q : b.W => range (a.M.repr q.val))
  let B := ⋃ q : b.W, range (fun i : (b.label q.val).dom =>
    a.M.repr q.val '' side (E i.val) ((b.label q.val).bit i))
  let P := range (fun r : I => a.M.repr r.val.1 '' range (a.M.repr r.val.2))
  let N := compl '' P
  let L := range (fun r : J => (a.M.repr r.val.1 '' r.val.2)ᶜ)
  let U := R ∪ B ∪ P ∪ N ∪ L
  have hR : #R < boundingNumber := mk_range_le.trans_lt b.Wsmall
  have hB : #B < boundingNumber := (card_iUnion_lt_iff_forall_of_isRegular
    boundingNumber_regular b.Wsmall).mpr (fun q => mk_range_le.trans_lt (b.labelSmall q.val))
  have hP : #P < boundingNumber := mk_range_le.trans_lt (b.primitiveReq_small a K hbs)
  have hN : #N < boundingNumber := mk_image_le.trans_lt hP
  have hL : #L < boundingNumber := mk_range_le.trans_lt (b.deleteReq_small a K hbs)
  have hU : #U < boundingNumber := by
    have h₁ : #(R ∪ B : Set (Set ℕ)) < boundingNumber := (mk_union_le _ _).trans_lt
      (add_lt_of_lt aleph0_lt_boundingNumber.le hR hB)
    have h₂ : #(R ∪ B ∪ P : Set (Set ℕ)) < boundingNumber := (mk_union_le _ _).trans_lt
      (add_lt_of_lt aleph0_lt_boundingNumber.le h₁ hP)
    have h₃ : #(R ∪ B ∪ P ∪ N : Set (Set ℕ)) < boundingNumber := (mk_union_le _ _).trans_lt
      (add_lt_of_lt aleph0_lt_boundingNumber.le h₂ hN)
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_lt_boundingNumber.le h₃ hL)

  let X (n : ℕ) := (b.condition n).rows

  have cut (V : Set ℕ) (n : ℕ) : ∃ m : ℕ, K.sat (b.condition n) V →
      ∀ i > m, X n i ⊆ V := by
    by_cases h : K.sat (b.condition n) V
    · obtain ⟨N,hN⟩ := h
      exact ⟨N,fun _ i hi => hN i hi.le⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose c hc using cut
  obtain ⟨g,hg⟩ := bounding_of_card_lt hU (fun u n => c u.val n)
  choose p hp hpl using fun n k => infinite_tail_point (b.condition n).support (g n + k + 1)
  let idx : ℕ → ℕ := Nat.rec (p 0 0) (fun n k => p (n+1) k)
  have idx_mem (n : ℕ) : ¬ InIdeal a.family (X n (idx n)) := by
    cases n
    · exact hp 0 0
    · rename_i n; exact hp (n+1) (idx n)
  have idx_bound (n : ℕ) : g n < idx n := by
    cases n
    · have h := hpl 0 0
      change g 0 < p 0 0
      omega
    · rename_i n
      have h := hpl (n+1) (idx n)
      change g (n+1) < p (n+1) (idx n)
      omega
  have idx_inc : StrictMono idx := strictMono_nat_of_lt_succ (fun n => by
    have h := hpl (n+1) (idx n)
    change idx n < p (n+1) (idx n)
    omega)
  let mask (n : ℕ) := X n (idx n)
  have serve (V : Set ℕ) (hV : V ∈ U)
      (h : ∃ N, ∀ n ≥ N, K.sat (b.condition n) V) : ∃ N, ∀ n ≥ N, mask n ⊆ V := by
    obtain ⟨N,hN⟩ := h
    obtain ⟨M,hM⟩ := hg ⟨V,hV⟩
    refine ⟨max N M,fun n hn => ?_⟩
    exact hc V n (hN n ((le_max_left _ _).trans hn)) (idx n)
      ((hM n ((le_max_right _ _).trans hn)).trans_lt (idx_bound n))
  refine ⟨⟨mask,idx_mem,b.W,b.Wsmall.trans_eq hbs,b.one_mem,b.label,b.fresh,?_,?_,?_,?_⟩,idx,idx_inc,?_⟩
  · intro q hq
    exact serve _ (Or.inl (Or.inl (Or.inl (Or.inl (mem_range_self (⟨q,hq⟩ : b.W)))))) (b.range_tail q hq)
  · intro q hq i
    exact serve _ (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨q,hq⟩,mem_range_self i⟩))))) (b.bit_tail q hq i)
  · intro q hq p l hl he
    let r : I := ⟨(q,p),hq,l,hl,he⟩
    obtain ⟨N₀,hn|⟨hp,hs⟩⟩ := b.primitive_tail q hq p l hl he
    · obtain ⟨M,hM⟩ := serve _ (Or.inl (Or.inr ⟨_,mem_range_self r,rfl⟩)) ⟨N₀,hn⟩
      exact ⟨M,Or.inl hM⟩
    · obtain ⟨M,hM⟩ := serve _ (Or.inl (Or.inl (Or.inr (mem_range_self r)))) ⟨N₀,hs⟩
      exact ⟨M,Or.inr ⟨hp,hM⟩⟩
  · intro q hq C l hl he
    let r : J := ⟨(q,C),hq,l,hl,he⟩
    exact serve _ (Or.inr (mem_range_self r)) (b.delete_tail q hq C l hl he)
  · intro n
    have h : mask n ⊆ r.rows (idx n) := hb n (idx n)
    exact h.trans diff_subset

#print axioms Stage.highRawBranchRead_exists
#print axioms rowHighConditions
#print axioms Stage.highRowBranchRead_exists

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
