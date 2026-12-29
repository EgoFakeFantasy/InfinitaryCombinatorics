import Formalizations.KatetovMaximalMADSplitting.BranchRead
import Formalizations.KatetovMaximalMADSplitting.SmallRefinement
import InfinitaryCombinatorics.Invariants.Cofinality

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal Invariants

/-- Concrete high-s conditions use almost-containment (raw sets) or eventual
whole-row containment (row conditions). This interface only packages the
already proved refinement and common-map splitting lemmas. -/
structure HighConditions (A : Set (Set ℕ)) (E : SIndex → Set ℕ) where
  C : Type
  below : C → C → Prop
  refl : ∀ c, below c c
  trans : ∀ {c d e}, below c d → below d e → below c e
  sat : C → Set ℕ → Prop
  sat_persist : ∀ {c d U}, below c d → sat d U → sat c U
  sat_almost : ∀ {c U V}, sat c U → AlmostSubset U V → sat c V
  sat_inter : ∀ {c U V}, sat c U → sat c V → sat c (U ∩ V)
  sat_univ : ∀ c, sat c univ
  sat_disjoint : ∀ {c U V}, sat c U → sat c V → Disjoint U V → False
  refine : ∀ {ι υ : Type}, #ι < boundingNumber → #υ < boundingNumber →
    ∀ (c : C) (T : ι → Set ℕ) (F : υ → Set ℕ),
      (∀ j, InIdeal A (F j)) →
      ∃ d : C, below d c ∧ (∃ v : ι → Bool, ∀ i, sat d (side (T i) (v i))) ∧
        ∀ j, sat d (F j)ᶜ
  split : ∀ {ι : Type}, #ι < boundingNumber →
    ∀ (Q : ι → ℕ → ℕ), (∀ q, StrictMono (Q q)) →
    ∀ D : Bool → C, (∀ q j, sat (D j) (range (Q q))) →
      ∃ e : SIndex, ∃ Y : Bool → C, (∀ j, below (Y j) (D j)) ∧
        ∀ q j, sat (Y j) (Q q '' side (E e) j)

noncomputable def rawHighConditions {A : Set (Set ℕ)} (ha : ADFamily A)
    (hbs : boundingNumber ≤ R0.splittingNumber)
    (E : SIndex → Set ℕ) (hE : WholeBlockBank E) : HighConditions A E where
  C := {X : Set ℕ // ¬ InIdeal A X}
  below := fun c d => c.val ⊆ d.val
  refl := fun _ => Subset.rfl
  trans := fun h h' => h.trans h'
  sat := fun c U => AlmostSubset c.val U
  sat_persist := fun h hs => (almostSubset_of_subset h).trans hs
  sat_almost := fun h h' => h.trans h'
  sat_inter := by
    intro c U V h h'
    apply (h.union h').subset
    intro x hx
    by_cases he : x ∈ U
    · exact Or.inr ⟨hx.1,fun he' => hx.2 ⟨he,he'⟩⟩
    · exact Or.inl ⟨hx.1,he⟩
  sat_univ := fun c => almostSubset_of_subset (subset_univ c.val)
  sat_disjoint := by
    intro c U V hU hV hd
    apply c.property
    apply inIdeal_of_finite A
    apply (hU.union hV).subset
    intro x hx
    by_cases he : x ∈ U
    · exact Or.inr ⟨hx,fun h => Set.disjoint_left.mp hd he h⟩
    · exact Or.inl ⟨hx,he⟩
  refine := by
    intro ι υ hi hu c T F hF
    obtain ⟨Y,hy,hyp,hv,hf⟩ := small_refine_raw hbs hi hu ha c.property T F hF
    refine ⟨⟨Y,hyp⟩,hy,hv,fun j => ?_⟩
    simpa [AlmostSubset,Set.sdiff_eq] using hf j
  split := by
    intro ι hc Q hQ D hD
    obtain ⟨e,B,hB,hs⟩ := simultaneous_raw_split hc ha E hE Q hQ
      (fun j => (D j).val) (fun j => (D j).property) hD
    exact ⟨e,fun j => ⟨B j,(hB j).2⟩,fun j => (hB j).1,hs⟩

variable {A : Set (Set ℕ)} {E : SIndex → Set ℕ} (C : HighConditions A E)
variable {P : Type} [Monoid P] (M : MapSystem P)

/-- A node's active maps and label domains have cardinality below b. -/
structure HighNode where
  cond : C.C
  active : Set P
  small : #active < boundingNumber
  contains_one : 1 ∈ active
  range_sat : ∀ q ∈ active, C.sat cond (range (M.repr q))
  label : P → Label
  bounded : ∀ q, (label q).dom = ∅ ∨ ∃ i : SIndex, (label q).dom = Iic i
  labelled : ∀ q ∈ active, ∀ i : (label q).dom,
    C.sat cond (M.repr q '' side (E i.val) ((label q).bit i))

def HighNode.Strengthens (b a : HighNode C M) : Prop :=
  C.below b.cond a.cond ∧ a.active ⊆ b.active ∧
    ∀ q ∈ a.active, (b.label q).Extends (a.label q)

theorem HighNode.strengthens_refl (a : HighNode C M) : a.Strengthens C M a :=
  ⟨C.refl _,Subset.rfl,fun _ _ => Label.extends_refl _⟩

theorem HighNode.strengthens_trans {a b d : HighNode C M} (h : d.Strengthens C M b)
    (h' : b.Strengthens C M a) : d.Strengthens C M a :=
  ⟨C.trans h.1 h'.1,h'.2.1.trans h.2.1,
    fun q hq => Label.extends_trans (h.2.2 q (h'.2.1 hq)) (h'.2.2 q hq)⟩

theorem HighNode.sat_persist {a b : HighNode C M} (h : b.Strengthens C M a)
    {U : Set ℕ} (hs : C.sat a.cond U) : C.sat b.cond U := C.sat_persist h.1 hs

private theorem bound_Iic (hbs : boundingNumber = R0.splittingNumber) (i : SIndex) :
    #(Iic i) < boundingNumber := by
  rw [show Iic i = insert i (Iio i) by ext x; simp [le_iff_lt_or_eq,or_comm]]
  apply mk_insert_le.trans_lt
  exact add_one_lt_of_lt aleph0_lt_boundingNumber.le (by rw [hbs]; exact lt_ord.mp (Ordinal.typein_lt_self i))

private theorem high_label_small (hbs : boundingNumber = R0.splittingNumber)
    {l : Label} (hl : l.dom = ∅ ∨ ∃ i : SIndex, l.dom = Iic i) : #l.dom < boundingNumber := by
  rcases hl with h|⟨i,hi⟩
  · rw [h]; exact (le_aleph0_iff_set_countable.mpr countable_empty).trans_lt aleph0_lt_boundingNumber
  · rw [hi]; exact bound_Iic hbs i

private theorem high_prefix_small (l : Label) (hl : #l.dom < boundingNumber) :
    #{k : Label | l.Extends k} < boundingNumber := by
  apply (mk_le_of_injective l.prefixCode_injective).trans_lt
  simpa only [mk_option] using add_one_lt_of_lt aleph0_lt_boundingNumber.le hl

private theorem high_index_bound {ι : Type} (hbs : boundingNumber = R0.splittingNumber)
    (hc : #ι < boundingNumber) (d : ι → SIndex) : ∃ i, ∀ n, d n < i := by
  classical
  have hr : R0.splittingNumber.IsRegular := hbs ▸ boundingNumber_regular
  by_contra! h
  have he : (⋃ n, Iic (d n)) = (univ : Set SIndex) := by
    ext x
    exact ⟨fun _ => mem_univ _,fun _ => by obtain ⟨n,hn⟩ := h x; exact mem_iUnion.mpr ⟨n,hn⟩⟩
  have sm := (card_iUnion_lt_iff_forall_of_isRegular boundingNumber_regular hc).mpr
    (fun n => bound_Iic hbs (d n))
  rw [he,mk_univ,mk_ord_toType,← hbs] at sm
  exact lt_irrefl _ sm

private theorem high_same_bit (c : C.C) (q : P) (i : SIndex) (v w : Bool)
    (hv : C.sat c (M.repr q '' side (E i) v))
    (hw : C.sat c (M.repr q '' side (E i) w)) : v = w := by
  by_contra hn
  have he : w = !v := by cases v <;> cases w <;> simp_all
  apply C.sat_disjoint hv hw
  rw [he,side_flip]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  have h := (M.injective q) eq
  exact hy (h ▸ hx)

def HighNode.changeCond (a : HighNode C M) (d : C.C) (hd : C.below d a.cond) :
    HighNode C M where
  cond := d
  active := a.active
  small := a.small
  contains_one := a.contains_one
  range_sat := fun q hq => C.sat_persist hd (a.range_sat q hq)
  label := a.label
  bounded := a.bounded
  labelled := fun q hq i => C.sat_persist hd (a.labelled q hq i)

theorem HighNode.changeCond_strengthens (a : HighNode C M) (d : C.C)
    (hd : C.below d a.cond) : (a.changeCond C M d hd).Strengthens C M a :=
  ⟨hd,Subset.rfl,fun q _ => Label.extends_refl _⟩

theorem HighNode.upper_bound (hbs : boundingNumber = R0.splittingNumber)
    (a : HighNode C M) : ∃ i : SIndex, ∀ q ∈ a.active, ∀ k ∈ (a.label q).dom, k < i := by
  let U := ⋃ q : a.active, (a.label q.val).dom
  have hU : #U < boundingNumber := (card_iUnion_lt_iff_forall_of_isRegular
    boundingNumber_regular a.small).mpr (fun q => high_label_small hbs (a.bounded q.val))
  obtain ⟨i,hi⟩ := high_index_bound hbs hU (fun k : U => k.val)
  exact ⟨i,fun q hq k hk => hi ⟨k,mem_iUnion.mpr ⟨⟨q,hq⟩,hk⟩⟩⟩

/-- Decide every bit through a prescribed common upper coordinate for all
currently active maps; prior assignments are preserved by disjointness. -/
theorem HighNode.widen (hbs : boundingNumber = R0.splittingNumber)
    (a : HighNode C M) (d : SIndex) (hbound : ∀ q ∈ a.active, (a.label q).dom ⊆ Iic d) :
    ∃ b : HighNode C M, b.Strengthens C M a ∧ b.active = a.active ∧
      ∀ q ∈ b.active, (b.label q).dom = Iic d := by
  classical
  let I := a.active × Iic d
  have hI : #I < boundingNumber := by
    rw [mk_prod,lift_id,lift_id]
    exact mul_lt_of_lt aleph0_lt_boundingNumber.le a.small (bound_Iic hbs d)
  let T (r : I) := M.repr r.1.val '' E r.2.val
  obtain ⟨c,hc,⟨v,hv⟩,_⟩ := C.refine hI
    (show #Empty < boundingNumber by rw [mk_empty]; exact zero_lt_one.trans (one_lt_aleph0.trans aleph0_lt_boundingNumber))
    a.cond T (fun j : Empty => j.elim) (fun j => j.elim)
  let lab (q : P) : Label :=
    ⟨Iic d,fun _ _ h hk => h.trans hk,fun i => if hq : q ∈ a.active then v (⟨q,hq⟩,i) else false⟩
  have dom (q : P) (_hq : q ∈ a.active) : (lab q).dom = Iic d := rfl
  have hbit (q : P) (hq : q ∈ a.active) (i : (lab q).dom) :
      C.sat c (M.repr q '' side (E i.val) ((lab q).bit i)) := by
    have hij : i.val ∈ Iic d := dom q hq ▸ i.property
    let r : I := (⟨q,hq⟩,⟨i.val,hij⟩)
    have hs := hv r
    have hr := C.sat_persist hc (a.range_sat q hq)
    have eq : (lab q).bit i = v r := by simp [lab,hq,r]
    rw [eq]
    cases h : v r with
    | true => rw [h] at hs; simpa [side,T,r] using hs
    | false =>
      have hs' : C.sat c (M.repr q '' E i.val)ᶜ := by rw [h] at hs; simpa [side,T,r] using hs
      have eqS : range (M.repr q) ∩ (M.repr q '' E i.val)ᶜ =
          M.repr q '' side (E i.val) false := by
        ext x
        constructor
        · rintro ⟨⟨n,rfl⟩,hn⟩
          exact ⟨n,by simpa [side] using fun h => hn ⟨n,h,rfl⟩,rfl⟩
        · rintro ⟨n,hn,rfl⟩
          refine ⟨mem_range_self n,?_⟩
          rintro ⟨k,hk,he⟩
          exact (show n ∉ E i.val by simpa [side] using hn) ((M.injective q he) ▸ hk)
      rw [← eqS]
      exact C.sat_inter hr hs'
  let b : HighNode C M := ⟨c,a.active,a.small,a.contains_one,
    fun q hq => C.sat_persist hc (a.range_sat q hq),lab,
    fun _ => Or.inr ⟨d,rfl⟩,
    hbit⟩
  refine ⟨b,⟨hc,Subset.rfl,fun q hq => ?_⟩,rfl,dom⟩
  have sub : (a.label q).dom ⊆ (lab q).dom := by rw [dom q hq]; exact hbound q hq
  refine ⟨sub,fun i => ?_⟩
  exact high_same_bit C M c q i.val _ _ (hbit q hq ⟨i.val,sub i.property⟩)
    (C.sat_persist hc (a.labelled q hq i))

/-- A single common interval splitter separates all common active maps. -/
theorem HighNode.split_pair (hbs : boundingNumber = R0.splittingNumber) (a b : HighNode C M) :
    ∃ a' b' : HighNode C M, a'.Strengthens C M a ∧ b'.Strengthens C M b ∧
      a'.active = a.active ∧ b'.active = b.active ∧
      ∀ q ∈ a'.active, q ∈ b'.active → (a'.label q).Incompatible (b'.label q) := by
  classical
  let I := a.active ∩ b.active
  let Q (q : I) := M.repr q.val
  let D (j : Bool) := if j then a.cond else b.cond
  have hI : #I < boundingNumber := (mk_le_mk_of_subset inter_subset_left).trans_lt a.small
  obtain ⟨e,Y,hY,hs⟩ := C.split hI Q (fun q => M.strictMono q.val) D (by
    intro q j
    cases j
    · exact b.range_sat q.val q.property.2
    · exact a.range_sat q.val q.property.1)
  let c := a.changeCond C M (Y true) (hY true)
  let d := b.changeCond C M (Y false) (hY false)
  obtain ⟨i,hi⟩ := a.upper_bound C M hbs
  obtain ⟨j,hj⟩ := b.upper_bound C M hbs
  let z := max e (max i j)
  have hZc : ∀ q ∈ c.active, (c.label q).dom ⊆ Iic z := by
    intro q hq x hx
    exact ((hi q hq x hx).le.trans (le_max_left _ _)).trans (le_max_right _ _)
  have hZd : ∀ q ∈ d.active, (d.label q).dom ⊆ Iic z := by
    intro q hq x hx
    exact ((hj q hq x hx).le.trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨a',ha',haact,halab⟩ := c.widen C M hbs z hZc
  obtain ⟨b',hb',hbact,hblab⟩ := d.widen C M hbs z hZd
  refine ⟨a',b',HighNode.strengthens_trans C M ha' (a.changeCond_strengthens C M _ _),
    HighNode.strengthens_trans C M hb' (b.changeCond_strengthens C M _ _),haact,hbact,?_⟩
  intro q hqa hqb
  have hqa' : q ∈ a.active := haact ▸ hqa
  have hqb' : q ∈ b.active := hbact ▸ hqb
  let u : (a'.label q).dom := ⟨e,(halab q hqa).symm ▸ (show e ∈ Iic z from show e ≤ z from le_max_left _ _)⟩
  let v : (b'.label q).dom := ⟨e,(hblab q hqb).symm ▸ (show e ∈ Iic z from show e ≤ z from le_max_left _ _)⟩
  have hu : (a'.label q).bit u = true :=
    high_same_bit C M a'.cond q e _ _ (a'.labelled q hqa u)
      (C.sat_persist ha'.1 (hs ⟨q,hqa',hqb'⟩ true))
  have hv : (b'.label q).bit v = false :=
    high_same_bit C M b'.cond q e _ _ (b'.labelled q hqb v)
      (C.sat_persist hb'.1 (hs ⟨q,hqa',hqb'⟩ false))
  exact ⟨u,v,rfl,by rw [hu,hv]; decide⟩

theorem high_separate_pairs (hbs : boundingNumber = R0.splittingNumber)
    {I : Type} (a : I → HighNode C M) (T : Set (I × I)) (hT : T.Finite)
    (hvalid : ∀ t ∈ T, t.1 ≠ t.2) :
    ∃ b : I → HighNode C M, (∀ i, (b i).Strengthens C M (a i)) ∧
      (∀ i, (b i).active = (a i).active) ∧
      ∀ t ∈ T, ∀ q ∈ (b t.1).active, q ∈ (b t.2).active →
        ((b t.1).label q).Incompatible ((b t.2).label q) := by
  classical
  induction T,hT using Set.Finite.induction_on with
  | empty => exact ⟨a,fun _ => HighNode.strengthens_refl C M _,fun _ => rfl,by simp⟩
  | @insert t T ht hT ih =>
    obtain ⟨b,hb,hba,hsep⟩ := ih (fun t ht => hvalid t (mem_insert_of_mem _ ht))
    have ht' := hvalid t (mem_insert _ _)
    obtain ⟨c,d,hc,hd,hac,had,hi⟩ := HighNode.split_pair C M hbs (b t.1) (b t.2)
    let e (i : I) := if i = t.1 then c else if i = t.2 then d else b i
    have hep (i : I) : (e i).Strengthens C M (b i) := by
      by_cases h : i = t.1
      · subst i; simp [e,hc]
      · by_cases h' : i = t.2
        · subst i; simp [e,h,hd]
        · simpa [e,h,h'] using HighNode.strengthens_refl C M (b i)
    have heq (i : I) : (e i).active = (b i).active := by
      by_cases h : i = t.1
      · subst i; simp [e,hac]
      · by_cases h' : i = t.2
        · subst i; simp [e,h,had]
        · simp [e,h,h']
    refine ⟨e,fun i => HighNode.strengthens_trans C M (hep i) (hb i),
      fun i => (heq i).trans (hba i),?_⟩
    intro z hz q hq hq'
    rcases mem_insert_iff.mp hz with rfl|hz
    · simpa [e,ht'.symm] using hi q (by simpa [e] using hq) (by simpa [e,ht'.symm] using hq')
    · have hq₁ : q ∈ (b z.1).active := heq z.1 ▸ hq
      have hq₂ : q ∈ (b z.2).active := heq z.2 ▸ hq'
      exact Label.incompatible_of_extends (hsep z hz q hq₁ hq₂)
        ((hep z.1).2.2 q hq₁) ((hep z.2).2.2 q hq₂)

theorem high_separate_layer (hbs : boundingNumber = R0.splittingNumber)
    {I : Type} [Finite I] (a : I → HighNode C M) :

    ∃ b : I → HighNode C M, (∀ i, (b i).Strengthens C M (a i)) ∧
      (∀ i, (b i).active = (a i).active) ∧
      ∀ i j, i ≠ j → ∀ q ∈ (b i).active, q ∈ (b j).active →
        ((b i).label q).Incompatible ((b j).label q) := by
  classical
  let T := {t : I × I | t.1 ≠ t.2}
  obtain ⟨b,hb,hba,hsep⟩ := high_separate_pairs C M hbs a T (toFinite T) (fun _ h => h)
  exact ⟨b,hb,hba,fun i j h => hsep (i,j) h⟩

variable {E : SIndex → Set ℕ} (a : Stage E)
variable (K : HighConditions a.family E)

def HighNode.PrimitiveReq (n : HighNode K a.M) : Set (a.P × a.P) :=
  {t | t.1 ∈ n.active ∧ ∃ l, (t.2.val,l) ∈ a.primitive ∧ (n.label t.1).Extends l}

def HighNode.DeleteReq (n : HighNode K a.M) : Set (a.P × Set ℕ) :=
  {t | t.1 ∈ n.active ∧ ∃ l, (t.2,l) ∈ a.small ∧ (n.label t.1).Extends l}

theorem HighNode.primitiveReq_small (hbs : boundingNumber = R0.splittingNumber)
    (n : HighNode K a.M) : #(n.PrimitiveReq a K) < boundingNumber := by
  classical
  let U (q : n.active) := ⋃ l : {l : Label | (n.label q.val).Extends l},
    {h : a.P | (h.val,l.val) ∈ a.primitive}
  have hU (q : n.active) : #(U q) < boundingNumber := by
    apply (card_iUnion_lt_iff_forall_of_isRegular boundingNumber_regular
      (high_prefix_small _ (high_label_small hbs (n.bounded q.val)))).mpr
    intro l
    let f : {h : a.P | (h.val,l.val) ∈ a.primitive} →
        {h : MapClass | (h,l.val) ∈ a.primitive} := fun h => ⟨h.val.val,h.property⟩
    have hin : Function.Injective f := fun p q h => Subtype.ext (Subtype.ext (congrArg (fun z : {h : MapClass | (h,l.val) ∈ a.primitive} => z.val) h))
    exact (mk_le_of_injective hin).trans_lt (hbs ▸ a.primitive_count l.val)
  have hsm : #(⋃ q : n.active, (fun h : a.P => (q.val,h)) '' U q) < boundingNumber :=
    (card_iUnion_lt_iff_forall_of_isRegular boundingNumber_regular n.small).mpr
      (fun q => mk_image_le.trans_lt (hU q))
  apply (mk_le_mk_of_subset ?_).trans_lt hsm
  rintro ⟨q,h⟩ ⟨hq,l,hl,he⟩
  exact mem_iUnion.mpr ⟨⟨q,hq⟩,h,mem_iUnion.mpr ⟨⟨l,he⟩,hl⟩,rfl⟩

theorem HighNode.deleteReq_small (hbs : boundingNumber = R0.splittingNumber)
    (n : HighNode K a.M) : #(n.DeleteReq a K) < boundingNumber := by
  classical
  let U (q : n.active) := ⋃ l : {l : Label | (n.label q.val).Extends l},
    {C : Set ℕ | (C,l.val) ∈ a.small}
  have hU (q : n.active) : #(U q) < boundingNumber := by
    apply (card_iUnion_lt_iff_forall_of_isRegular boundingNumber_regular
      (high_prefix_small _ (high_label_small hbs (n.bounded q.val)))).mpr
    exact fun l => hbs ▸ a.small_count l.val
  have hsm : #(⋃ q : n.active, (fun C : Set ℕ => (q.val,C)) '' U q) < boundingNumber :=
    (card_iUnion_lt_iff_forall_of_isRegular boundingNumber_regular n.small).mpr
      (fun q => mk_image_le.trans_lt (hU q))
  apply (mk_le_mk_of_subset ?_).trans_lt hsm
  rintro ⟨q,C⟩ ⟨hq,l,hl,he⟩
  exact mem_iUnion.mpr ⟨⟨q,hq⟩,C,mem_iUnion.mpr ⟨⟨l,he⟩,hl⟩,rfl⟩

def HighNode.Processed (n m : HighNode K a.M) : Prop :=
  (∀ q ∈ n.active, ∀ h : a.P, ∀ l, (h.val,l) ∈ a.primitive →
    (n.label q).Extends l →
    K.sat m.cond (a.M.repr q '' range (a.M.repr h))ᶜ ∨
      (q*h ∈ m.active ∧ K.sat m.cond (a.M.repr q '' range (a.M.repr h)))) ∧
  (∀ q ∈ n.active, ∀ C l, (C,l) ∈ a.small → (n.label q).Extends l →
    K.sat m.cond (a.M.repr q '' C)ᶜ)

theorem HighNode.processed_persist {n m b : HighNode K a.M}
    (h : n.Processed a K m) (hb : b.Strengthens K a.M m) : n.Processed a K b := by
  refine ⟨fun q hq p l hl he => ?_,fun q hq C l hl he => K.sat_persist hb.1 (h.2 q hq C l hl he)⟩
  rcases h.1 q hq p l hl he with hn|⟨hp,hs⟩
  · exact Or.inl (K.sat_persist hb.1 hn)
  · exact Or.inr ⟨hb.2.1 hp,K.sat_persist hb.1 hs⟩

/-- All primitive and deletion tasks at this node are decided simultaneously.
Exactly the affirmative primitive products become newly active. -/
theorem HighNode.process (hbs : boundingNumber = R0.splittingNumber) (n : HighNode K a.M) :
    ∃ m : HighNode K a.M, m.Strengthens K a.M n ∧ n.Processed a K m := by
  classical
  let I := n.PrimitiveReq a K
  let J := n.DeleteReq a K
  let T (r : I) := a.M.repr r.val.1 '' range (a.M.repr r.val.2)
  let F (r : J) := a.M.repr r.val.1 '' r.val.2
  have hF (r : J) : InIdeal a.family (F r) := by
    obtain ⟨_,l,hl,_⟩ := r.property
    exact reducedFamily_image a.M a.seeds r.val.1 (a.small_ideal r.val.2 l hl)
  obtain ⟨c,hc,⟨v,hv⟩,hf⟩ := K.refine (n.primitiveReq_small a K hbs)
    (n.deleteReq_small a K hbs) n.cond T F hF
  let V := {r : I | v r = true}
  let act : Set a.P := n.active ∪ (fun r : I => r.val.1*r.val.2) '' V
  have hact : #act < boundingNumber := by
    apply (mk_union_le _ _).trans_lt
    apply add_lt_of_lt aleph0_lt_boundingNumber.le n.small
    exact mk_image_le.trans_lt ((mk_le_mk_of_subset (subset_univ V)).trans_lt
      (by rw [mk_univ]; exact n.primitiveReq_small a K hbs))
  have hrange (q : a.P) (hq : q ∈ act) : K.sat c (range (a.M.repr q)) := by
    rcases hq with hq|⟨r,hr,rfl⟩
    · exact K.sat_persist hc (n.range_sat q hq)
    · have h' : K.sat c (T r) := by simpa [side,show v r = true from hr] using hv r
      exact K.sat_almost h' (mul_range_almost a.M r.val.1 r.val.2).1
  let lab (q : a.P) := if q ∈ n.active then n.label q else Label.empty
  let m : HighNode K a.M :=
    ⟨c,act,hact,Or.inl n.contains_one,hrange,lab,
      fun q => by by_cases hq : q ∈ n.active
                  · simpa [lab,hq] using n.bounded q
                  · exact Or.inl (by simp [lab,hq,Label.empty]),
      by
        intro q hq
        by_cases he : q ∈ n.active
        · have h' : lab q = n.label q := if_pos he
          rw [show lab q = n.label q from h']
          exact fun i => K.sat_persist hc (n.labelled q he i)
        · have h' : lab q = Label.empty := if_neg he
          rw [show lab q = Label.empty from h']
          exact fun i => i.property.elim⟩
  refine ⟨m,⟨hc,subset_union_left,fun q hq => ?_⟩,?_⟩
  · simpa [m,lab,hq] using Label.extends_refl (n.label q)
  · refine ⟨fun q hq h l hl he => ?_,fun q hq C l hl he => hf ⟨(q,C),hq,l,hl,he⟩⟩
    let r : I := ⟨(q,h),hq,l,hl,he⟩
    cases h : v r with
    | false => exact Or.inl (by simpa [side,h,T,r,m] using hv r)
    | true => exact Or.inr ⟨Or.inr ⟨r,h,rfl⟩,by simpa [side,h,T,r,m] using hv r⟩

/-- Finite level history. Processing each parent once suffices because all
its completed decisions persist under further strengthening. -/
structure HighHistory (n : ℕ) where
  nodeAt : List Bool → HighNode K a.M
  below : ∀ s, s.length ≤ n → ∀ m ≤ s.length,
    (nodeAt s).Strengthens K a.M (nodeAt (s.take m))
  separated : ∀ s t, s.length = t.length → s.length ≤ n → s ≠ t →
    ∀ q ∈ (nodeAt s).active, q ∈ (nodeAt t).active →
      ((nodeAt s).label q).Incompatible ((nodeAt t).label q)
  served : ∀ s, s.length ≤ n → ∀ m < s.length, (nodeAt (s.take m)).Processed a K (nodeAt s)

def HighHistory.init (r : HighNode K a.M) : HighHistory a K 0 where
  nodeAt _ := r
  below _ _ _ _ := HighNode.strengthens_refl K a.M r
  separated s t he hs hn := False.elim (hn (by
    have hs' : s = [] := List.length_eq_zero_iff.mp (by omega)
    have ht' : t = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hs',ht']))
  served _ _ _ hm := by omega

theorem HighHistory.extend (hbs : boundingNumber = R0.splittingNumber)
    {n : ℕ} (H : HighHistory a K n) :
    ∃ H' : HighHistory a K (n+1), ∀ s, s.length ≤ n → H'.nodeAt s = H.nodeAt s := by
  classical
  choose v hv hs using fun s : PathAt (n+1) => (H.nodeAt (s.val.take n)).process a K hbs
  obtain ⟨b,hb,_,hsep⟩ := high_separate_layer K a.M hbs v
  let new (s : List Bool) := if he : s.length = n+1 then b ⟨s,he⟩ else H.nodeAt s
  have old (s : List Bool) (he : s.length ≤ n) : new s = H.nodeAt s := by
    simp [new,show s.length ≠ n+1 by omega]
  have fresh (s : List Bool) (he : s.length = n+1) : new s = b ⟨s,he⟩ := by simp [new,he]
  have hdesc (s : PathAt (n+1)) :
      (b s).Strengthens K a.M (H.nodeAt (s.val.take n)) :=
    HighNode.strengthens_trans K a.M (hb s) (hv s)
  refine ⟨⟨new,?_,?_,?_⟩,old⟩
  · intro s hsl m hm
    by_cases h : s.length ≤ n
    · have ht : (s.take m).length ≤ n := by simp [List.length_take]; omega
      rw [old s h,old _ ht]
      exact H.below s h m hm
    · have he : s.length = n+1 := by omega
      by_cases hmn : m ≤ n
      · have ht : (s.take m).length ≤ n := by simp [List.length_take]; omega
        have hlen : (s.take n).length = n := by simp [List.length_take,he]
        rw [fresh s he,old _ ht]
        apply HighNode.strengthens_trans K a.M (hdesc ⟨s,he⟩)
        have hh := H.below (s.take n) hlen.le m (by rw [hlen]; exact hmn)
        simpa [List.take_take,min_eq_left hmn] using hh
      · have hh : m = s.length := by omega
        rw [hh,List.take_length]
        exact HighNode.strengthens_refl K a.M _
  · intro s t he hsl hn q hq hq'
    by_cases h : s.length ≤ n
    · have ht : t.length ≤ n := by omega
      rw [old s h] at hq
      rw [old t ht] at hq'
      rw [old s h,old t ht]
      exact H.separated s t he h hn q hq hq'
    · have h₁ : s.length = n+1 := by omega
      have h₂ : t.length = n+1 := by omega
      rw [fresh s h₁] at hq
      rw [fresh t h₂] at hq'
      rw [fresh s h₁,fresh t h₂]
      exact hsep ⟨s,h₁⟩ ⟨t,h₂⟩ (fun h => hn (congrArg Subtype.val h)) q hq hq'
  · intro s hsl m hm
    by_cases h : s.length ≤ n
    · have ht : (s.take m).length ≤ n := by simp [List.length_take]; omega
      rw [old s h,old _ ht]
      exact H.served s h m hm
    · have he : s.length = n+1 := by omega
      have ht : (s.take m).length ≤ n := by simp [List.length_take]; omega
      rw [fresh s he,old _ ht]
      by_cases hmn : m = n
      · subst m
        exact HighNode.processed_persist a K (hs ⟨s,he⟩) (hb ⟨s,he⟩)
      · have hlen : (s.take n).length = n := by simp [List.length_take,he]
        have hh := H.served (s.take n) hlen.le m (by rw [hlen]; omega)
        rw [List.take_take,min_eq_left (show m ≤ n by omega)] at hh
        exact HighNode.processed_persist a K hh (hdesc ⟨s,he⟩)

noncomputable def buildHighHistory (hbs : boundingNumber = R0.splittingNumber)
    (r : HighNode K a.M) : ∀ n, HighHistory a K n
  | 0 => HighHistory.init a K r
  | n+1 => (HighHistory.extend a K hbs (buildHighHistory hbs r n)).choose

theorem high_history_stable (hbs : boundingNumber = R0.splittingNumber)
    (r : HighNode K a.M) (n : ℕ) (s : List Bool) (hs : s.length ≤ n) :
    (buildHighHistory a K hbs r (n+1)).nodeAt s = (buildHighHistory a K hbs r n).nodeAt s :=
  (HighHistory.extend a K hbs (buildHighHistory a K hbs r n)).choose_spec s hs

theorem high_history_stable_le (hbs : boundingNumber = R0.splittingNumber)
    (r : HighNode K a.M) (s : List Bool) {n m : ℕ} (hs : s.length ≤ n) (hm : n ≤ m) :
    (buildHighHistory a K hbs r m).nodeAt s = (buildHighHistory a K hbs r n).nodeAt s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    change (buildHighHistory a K hbs r (n+k+1)).nodeAt s = _
    rw [high_history_stable a K hbs r _ _ (by omega),ih]

structure HighTree where
  nodeAt : List Bool → HighNode K a.M
  below : ∀ s m, m ≤ s.length → (nodeAt s).Strengthens K a.M (nodeAt (s.take m))
  separated : ∀ s t, s.length = t.length → s ≠ t →
    ∀ q ∈ (nodeAt s).active, q ∈ (nodeAt t).active →
      ((nodeAt s).label q).Incompatible ((nodeAt t).label q)
  served : ∀ s m, m < s.length → (nodeAt (s.take m)).Processed a K (nodeAt s)

noncomputable def buildHighTree (hbs : boundingNumber = R0.splittingNumber)
    (r : HighNode K a.M) : HighTree a K := by
  let H := buildHighHistory a K hbs r
  let T (s : List Bool) := (H s.length).nodeAt s
  have heq (s : List Bool) (m : ℕ) (hm : s.length ≤ m) : (H m).nodeAt s = T s :=
    high_history_stable_le a K hbs r s le_rfl hm
  refine ⟨T,?_,?_,?_⟩
  · intro s m hm
    have h := (H s.length).below s le_rfl m hm
    rw [heq s s.length le_rfl,heq (s.take m) s.length (by simp [List.length_take])] at h
    exact h
  · intro s t heq' hn q hq hq'
    have hh := (H s.length).separated s t heq' le_rfl hn q
    rw [heq s s.length le_rfl,heq t s.length heq'.ge] at hh
    exact hh hq hq'
  · intro s m hm
    have h := (H s.length).served s le_rfl m hm
    rw [heq s s.length le_rfl,heq (s.take m) s.length (by simp [List.length_take])] at h
    exact h

theorem buildHighTree_root (hbs : boundingNumber = R0.splittingNumber) (r : HighNode K a.M) :
    (buildHighTree a K hbs r).nodeAt [] = r := rfl

variable (T : HighTree a K)

def HighTree.branchNode (x : ℕ → Bool) (n : ℕ) : HighNode K a.M :=
  T.nodeAt (branchPrefix x n)

theorem HighTree.branch_below (x : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    HighNode.Strengthens K a.M (T.branchNode a K x n) (T.branchNode a K x m) := by
  have h' := T.below (branchPrefix x n) m (by simpa [branchPrefix_length] using h)
  simpa only [HighTree.branchNode,branchPrefix_take x h] using h'

def HighTree.branchActive (x : ℕ → Bool) : Set a.P :=
  ⋃ n, (T.branchNode a K x n).active

theorem HighTree.branchActive_small (x : ℕ → Bool) :
    #(T.branchActive a K x) < boundingNumber := by
  exact (card_iUnion_lt_iff_forall_of_isRegular boundingNumber_regular
    (mk_nat.trans_lt aleph0_lt_boundingNumber)).mpr (fun n => (T.branchNode a K x n).small)

theorem HighTree.branch_active_mono (x : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    (T.branchNode a K x m).active ⊆ (T.branchNode a K x n).active :=
  (T.branch_below a K x hmn).2.1

def HighTree.branchLabelDom (x : ℕ → Bool) (q : a.P) : Set SIndex :=
  {i | ∃ n, q ∈ (T.branchNode a K x n).active ∧
    i ∈ ((T.branchNode a K x n).label q).dom}

/-- The label on a branch is the union over stages at which the map is active.
The chosen membership stage for each coordinate does not affect its bit. -/
noncomputable def HighTree.branchLabel (x : ℕ → Bool) (q : a.P) : Label where
  dom := T.branchLabelDom a K x q
  lower := by
    intro i j hij hj
    obtain ⟨n,hq,hm⟩ := hj
    exact ⟨n,hq,((T.branchNode a K x n).label q).lower hij hm⟩
  bit i :=
    ((T.branchNode a K x (Classical.choose i.property)).label q).bit
      ⟨i.val,(Classical.choose_spec i.property).2⟩


theorem HighTree.branchLabel_extends (x : ℕ → Bool) (q : a.P) (n : ℕ)
    (hq : q ∈ (T.branchNode a K x n).active) :
    (T.branchLabel a K x q).Extends ((T.branchNode a K x n).label q) := by
  let sub : ((T.branchNode a K x n).label q).dom ⊆
      (T.branchLabel a K x q).dom := fun i hi => ⟨n,hq,hi⟩
  refine ⟨sub,fun i => ?_⟩
  let j : (T.branchLabel a K x q).dom := ⟨i.val,sub i.property⟩
  let m := Classical.choose j.property
  have hm := Classical.choose_spec j.property
  change ((T.branchNode a K x m).label q).bit ⟨i.val,hm.2⟩ =
    ((T.branchNode a K x n).label q).bit i
  rcases le_total m n with h|h
  · obtain ⟨s,hs⟩ := (T.branch_below a K x h).2.2 q hm.1
    exact (hs ⟨i.val,hm.2⟩).symm
  · obtain ⟨s,hs⟩ := (T.branch_below a K x h).2.2 q hq
    exact hs i

theorem HighTree.branchLabel_small (x : ℕ → Bool) (q : a.P)
    (hbs : boundingNumber = R0.splittingNumber) : #(T.branchLabel a K x q).dom < boundingNumber := by
  let D (n : ℕ) := ((T.branchNode a K x n).label q).dom
  have hD : #(⋃ n, D n) < boundingNumber := (card_iUnion_lt_iff_forall_of_isRegular
    boundingNumber_regular (mk_nat.trans_lt aleph0_lt_boundingNumber)).mpr
    (fun n => high_label_small hbs ((T.branchNode a K x n).bounded q))
  exact (mk_le_mk_of_subset (show (T.branchLabel a K x q).dom ⊆ ⋃ n, D n from
    fun i hi => by obtain ⟨n,_,hn⟩ := hi; exact mem_iUnion.mpr ⟨n,hn⟩)).trans_lt hD

/-- Every strictly smaller compatible old label is already an initial
segment of a finite node label: use a coordinate beyond the old domain. -/
theorem HighTree.branchLabel_capture (x : ℕ → Bool) (q : a.P) (l : Label)
    (he : (T.branchLabel a K x q).Extends l)
    (hn : ¬ l.Extends (T.branchLabel a K x q)) :
    ∃ n, q ∈ (T.branchNode a K x n).active ∧
      ((T.branchNode a K x n).label q).Extends l := by
  have hdom : ¬ (T.branchLabel a K x q).dom ⊆ l.dom := by
    intro hs
    have hEq := Label.eq_of_same_dom (Subset.antisymm hs he.choose) he
    rw [hEq] at hn
    exact hn (Label.extends_refl l)
  obtain ⟨i,hi,hil⟩ := not_subset.mp hdom
  obtain ⟨n,hq,hin⟩ := hi
  have hs : l.dom ⊆ ((T.branchNode a K x n).label q).dom := by
    intro j hj
    have hji : j ≤ i := by
      by_contra hh
      exact hil (l.lower (le_of_not_ge hh) hj)
    exact ((T.branchNode a K x n).label q).lower hji hin
  obtain ⟨u,hu⟩ := he
  obtain ⟨v,hv⟩ := T.branchLabel_extends a K x q n hq
  refine ⟨n,hq,hs,fun j => ?_⟩
  exact (hv ⟨j.val,hs j.property⟩).symm.trans (hu j)

theorem HighTree.branchLabel_incompatible {x y : ℕ → Bool} (hne : x ≠ y)
    (q : a.P) (hx : q ∈ T.branchActive a K x)
    (hy : q ∈ T.branchActive a K y) :
    (T.branchLabel a K x q).Incompatible (T.branchLabel a K y q) := by
  obtain ⟨a₁,ha⟩ := mem_iUnion.mp hx
  obtain ⟨b,hb⟩ := mem_iUnion.mp hy
  obtain ⟨d,hd⟩ := branchPrefix_diff hne
  let n := max d (max a₁ b)
  have hax : a₁ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hby : b ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hdx : d ≤ n := le_max_left _ _
  have hq := T.branch_active_mono a K x hax ha
  have hq' := T.branch_active_mono a K y hby hb
  have hdiff : branchPrefix x n ≠ branchPrefix y n := by
    intro he
    apply hd
    rw [← branchPrefix_take x hdx,← branchPrefix_take y hdx,he]
  have hi := T.separated (branchPrefix x n) (branchPrefix y n)
    (by simp [branchPrefix_length]) hdiff q hq hq'
  exact Label.incompatible_of_extends hi
    (T.branchLabel_extends a K x q n hq)
    (T.branchLabel_extends a K y q n hq')

/-- At most one branch can be read by a fixed old label at any fixed active
map. Counting the map-label pairs, not the length of the continuum, gives
a fresh branch even when c is singular. -/
theorem HighTree.fresh_branch (hp : #a.P < 𝔠) (R : Set Label) (hR : #R < 𝔠) :
    ∃ x : ℕ → Bool, ∀ q ∈ T.branchActive a K x, ∀ l ∈ R,
      ¬ l.Extends (T.branchLabel a K x q) := by
  classical
  by_contra! hn
  choose q hq l hl he using hn
  have hinj : Function.Injective (fun x => (q x, (⟨l x,hl x⟩ : R))) := by
    intro x y h
    by_contra hne
    have hqeq : q x = q y := congrArg Prod.fst h
    have hleq : l x = l y := congrArg (fun p : a.P × R => p.2.val) h
    have hi := T.branchLabel_incompatible a K hne (q x) (hq x) (hqeq.symm ▸ hq y)
    have hy : (l x).Extends (T.branchLabel a K y (q x)) := by
      rw [hqeq,hleq]
      exact he y
    obtain ⟨i,j,hij,hneq⟩ := Label.incompatible_of_extends hi (he x) hy
    exact hneq (congrArg (l x).bit (Subtype.ext hij))
  have hsmall : #(a.P × R) < 𝔠 := by
    rw [mk_prod,lift_id,lift_id]
    exact mul_lt_of_lt aleph0_le_continuum hp hR
  apply hsmall.not_ge
  simpa only [mk_arrow,lift_id,mk_bool,mk_nat,two_power_aleph0] using mk_le_of_injective hinj


structure HighRead where
  condition : ℕ → K.C
  descends : ∀ {m n}, m ≤ n → K.below (condition n) (condition m)
  W : Set a.P
  Wsmall : #W < boundingNumber
  one_mem : 1 ∈ W
  label : a.P → Label
  labelSmall : ∀ q, #(label q).dom < boundingNumber
  fresh : ∀ q ∈ W, ∀ l ∈ a.labels, ¬ l.Extends (label q)
  range_tail : ∀ q ∈ W, ∃ N, ∀ n ≥ N, K.sat (condition n) (range (a.M.repr q))
  bit_tail : ∀ q ∈ W, ∀ i : (label q).dom,
    ∃ N, ∀ n ≥ N, K.sat (condition n) (a.M.repr q '' side (E i.val) ((label q).bit i))
  primitive_tail : ∀ q ∈ W, ∀ h : a.P, ∀ l, (h.val,l) ∈ a.primitive →
    (label q).Extends l →
    ∃ N, (∀ n ≥ N, K.sat (condition n) (a.M.repr q '' range (a.M.repr h))ᶜ) ∨
      (q*h ∈ W ∧ ∀ n ≥ N, K.sat (condition n) (a.M.repr q '' range (a.M.repr h)))
  delete_tail : ∀ q ∈ W, ∀ C l, (C,l) ∈ a.small → (label q).Extends l →
    ∃ N, ∀ n ≥ N, K.sat (condition n) (a.M.repr q '' C)ᶜ

noncomputable def Stage.highRoot (c : K.C) : HighNode K a.M where
  cond := c
  active := {1}
  small := by rw [mk_singleton]; exact one_lt_aleph0.trans aleph0_lt_boundingNumber
  contains_one := mem_singleton _
  range_sat := by
    intro q hq
    subst q
    apply K.sat_almost (K.sat_univ c)
    have h := (a.M.one_repr.image (univ : Set ℕ)).2
    simpa only [image_univ, image_id, range_id] using h
  label := fun _ => Label.empty
  bounded := fun _ => Or.inl rfl
  labelled := fun _ _ i => i.property.elim

/-- Read a fresh branch of the high-s tree. All requests at each level have been
processed simultaneously; no enumeration of the active maps is assumed. -/
theorem Stage.highRead_exists (hbs : boundingNumber = R0.splittingNumber) (ha : a.Small)
    (c : K.C) :
    ∃ b : HighRead a K, ∀ n, K.below (b.condition n) c := by
  classical
  let r := a.highRoot K c
  let T := buildHighTree a K hbs r
  obtain ⟨x,hx⟩ := T.fresh_branch a K ha.1 a.labels (a.labels_small ha)
  let W := T.branchActive a K x
  let lab := T.branchLabel a K x
  let cond (n : ℕ) := (T.branchNode a K x n).cond
  have hroot : T.branchNode a K x 0 = r := buildHighTree_root a K hbs r
  have hanti {m n} (h : m ≤ n) : K.below (cond n) (cond m) :=
    (T.branch_below a K x h).1
  have serve (m : ℕ) : (T.branchNode a K x m).Processed a K (T.branchNode a K x (m+1)) := by
    have hp := T.served (branchPrefix x (m+1)) m (by rw [branchPrefix_length]; omega)
    rw [branchPrefix_take x (by omega)] at hp
    exact hp
  refine ⟨⟨cond,fun h => hanti h,W,T.branchActive_small a K x,?_,lab,
    fun q => T.branchLabel_small a K x q hbs,hx,?_,?_,?_,?_⟩,?_⟩
  · exact mem_iUnion.mpr ⟨0,(T.branchNode a K x 0).contains_one⟩
  · intro q hq
    obtain ⟨m,hm⟩ := mem_iUnion.mp hq
    exact ⟨m,fun n hn => K.sat_persist (hanti hn) ((T.branchNode a K x m).range_sat q hm)⟩
  · intro q hq i
    obtain ⟨m,hm,hi⟩ := i.property
    have hh := T.branchLabel_extends a K x q m hm
    have hbit : ((T.branchNode a K x m).label q).bit ⟨i.val,hi⟩ = (lab q).bit i :=
      (hh.choose_spec ⟨i.val,hi⟩).symm
    refine ⟨m,fun n hn => ?_⟩
    have h := K.sat_persist (hanti hn) ((T.branchNode a K x m).labelled q hm ⟨i.val,hi⟩)
    rw [hbit] at h
    exact h
  · intro q hq h l hl he
    have hl' : l ∈ a.labels := Or.inl ⟨(h.val,l),hl,rfl⟩
    obtain ⟨m,hm,he'⟩ := T.branchLabel_capture a K x q l he (hx q hq l hl')
    rcases (serve m).1 q hm h l hl he' with hneg|⟨hpos,hsub⟩
    · exact ⟨m+1,Or.inl (fun n hn => K.sat_persist (hanti hn) hneg)⟩
    · exact ⟨m+1,Or.inr ⟨mem_iUnion.mpr ⟨m+1,hpos⟩,fun n hn => K.sat_persist (hanti hn) hsub⟩⟩
  · intro q hq C l hl he
    have hl' : l ∈ a.labels := Or.inr ⟨(C,l),hl,rfl⟩
    obtain ⟨m,hm,he'⟩ := T.branchLabel_capture a K x q l he (hx q hq l hl')
    exact ⟨m+1,fun n hn => K.sat_persist (hanti hn) ((serve m).2 q hm C l hl he')⟩
  · intro n
    have h := hanti (Nat.zero_le n)
    change K.below (cond n) (T.branchNode a K x 0).cond at h
    rw [hroot] at h
    exact h

#print axioms HighNode.widen
#print axioms HighNode.split_pair
#print axioms HighNode.process
#print axioms Stage.highRead_exists

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
