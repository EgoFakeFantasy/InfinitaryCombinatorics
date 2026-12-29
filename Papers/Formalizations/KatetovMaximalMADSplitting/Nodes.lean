import Formalizations.KatetovMaximalMADSplitting.Labels

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set MADTheory SetIdeal Cardinal

variable {P : Type} [Monoid P] (M : MapSystem P) (J : SetIdeal ℕ) (E : SIndex → Set ℕ)

def Possible (D U : Set ℕ) : Prop := J.Positive (D ∩ U)
def Forced (D U : Set ℕ) : Prop := J.Small (· ∈ (D \ U))

theorem possible_of_forced {D U : Set ℕ} (hD : J.Positive D) (hU : Forced J D U) :
    Possible J D U := by
  intro h
  apply hD
  apply J.subset_small (J.union_small h hU)
  intro x hx
  exact or_iff_not_imp_right.mpr (fun hn => ⟨hx,not_not.mp (fun h' => hn ⟨hx,h'⟩)⟩)

theorem forced_mono {D D' U : Set ℕ} (h : D' ⊆ D) (hU : Forced J D U) :
    Forced J D' U := J.subset_small hU (fun _ hx => ⟨h hx.1,hx.2⟩)

theorem forced_cut {D U : Set ℕ} : Forced J (D ∩ U) U := by
  apply J.subset_small J.empty_small
  intro x hx
  exact False.elim (hx.2 hx.1.2)

theorem cut_diff_side (q : P) {D : Set ℕ} (hr : D ⊆ range (M.repr q))
    (e : Set ℕ) (v : Bool) :
    D \ (M.repr q '' side e v) = D ∩ (M.repr q '' side e (!v)) := by
  ext n
  constructor
  · intro hn
    obtain ⟨i,rfl⟩ := hr hn.1
    refine ⟨hn.1,⟨i,?_,rfl⟩⟩
    rw [side_flip]
    exact fun h => hn.2 ⟨i,h,rfl⟩
  · rintro ⟨hn,⟨i,hi,rfl⟩⟩
    refine ⟨hn,?_⟩
    rintro ⟨k,hk,he⟩
    have eq := M.injective q he
    subst k
    rw [side_flip] at hi
    exact hi hk

theorem forced_side_of_not_possible (q : P) {D : Set ℕ}
    (hr : D ⊆ range (M.repr q)) (e : Set ℕ) (v : Bool)
    (hn : ¬ Possible J D (M.repr q '' side e v)) :
    Forced J D (M.repr q '' side e (!v)) := by
  unfold Forced
  rw [cut_diff_side M q hr, Bool.not_not]
  exact not_not.mp hn

theorem forced_side_unique (q : P) {D : Set ℕ}
    (hD : J.Positive D) (hr : D ⊆ range (M.repr q))
    (e : Set ℕ) {v w : Bool}
    (hv : Forced J D (M.repr q '' side e v))
    (hw : Forced J D (M.repr q '' side e w)) : v = w := by
  by_contra hn
  have he : w = !v := by cases v <;> cases w <;> simp_all
  have hpos := possible_of_forced J hD hw
  unfold Forced at hv
  rw [cut_diff_side M q hr,← he] at hv
  exact hpos hv

/-- The exact active-map node state. All active ranges contain the whole mask.
Domains of node labels are empty or closed initial intervals; branch unions
will instead be lower sets without a final coordinate. -/
structure Node where
  mask : Set ℕ
  positive : J.Positive mask
  active : Set P
  contains_one : 1 ∈ active
  range_contains : ∀ q ∈ active, mask ⊆ range (M.repr q)
  label : P → Label
  bounded : ∀ q, (label q).dom = ∅ ∨ ∃ i : SIndex, (label q).dom = Iic i
  labelled : ∀ q ∈ active, ∀ i : (label q).dom,
    Forced J mask (M.repr q '' side (E i.val) ((label q).bit i))

def Node.Strengthens (a b : Node M J E) : Prop :=
  a.mask ⊆ b.mask ∧ b.active ⊆ a.active ∧
    ∀ q ∈ b.active, (a.label q).Extends (b.label q)

theorem Node.strengthens_refl (a : Node M J E) : a.Strengthens M J E a :=
  ⟨Subset.rfl,Subset.rfl,fun q _ => Label.extends_refl (a.label q)⟩

theorem Node.strengthens_trans {a b c : Node M J E}
    (ha : Node.Strengthens M J E a b) (hb : Node.Strengthens M J E b c) :
    Node.Strengthens M J E a c :=
  ⟨ha.1.trans hb.1,hb.2.1.trans ha.2.1,
    fun q hq => Label.extends_trans (ha.2.2 q (hb.2.1 hq)) (hb.2.2 q hq)⟩

def Node.cut (a : Node M J E) (U : Set ℕ) (hU : Possible J a.mask U) : Node M J E where
  mask := a.mask ∩ U
  positive := hU
  active := a.active
  contains_one := a.contains_one
  range_contains q hq := inter_subset_left.trans (a.range_contains q hq)
  label := a.label
  bounded := a.bounded
  labelled q hq i := forced_mono J inter_subset_left (a.labelled q hq i)

theorem Node.cut_strengthens (a : Node M J E) (U : Set ℕ) (hU : Possible J a.mask U) :
    Node.Strengthens M J E (a.cut M J E U hU) a :=
  ⟨inter_subset_left,Subset.rfl,fun q _ => Label.extends_refl (a.label q)⟩

def Node.CanSplit (a : Node M J E) (q : P) (i : SIndex) : Prop :=
  ∀ v : Bool, Possible J a.mask (M.repr q '' side (E i) v)

theorem Node.not_split_of_label (a : Node M J E) (q : P) (hq : q ∈ a.active)
    (i : (a.label q).dom) : ¬ a.CanSplit M J E q i.val := by
  intro hs
  have hf := a.labelled q hq i
  unfold Forced at hf
  rw [cut_diff_side M q (a.range_contains q hq)] at hf
  exact hs (!(a.label q).bit i) hf

theorem Node.forced_below (a : Node M J E) (q : P) (hq : q ∈ a.active)
    (i : SIndex) (hn : ¬ a.CanSplit M J E q i) :
    ∃ v : Bool, Forced J a.mask (M.repr q '' side (E i) v) := by
  classical
  by_contra! h
  apply hn
  intro v
  by_contra hp
  exact h (!v) (forced_side_of_not_possible M J q (a.range_contains q hq) (E i) v hp)

noncomputable def Node.firstSplit (a : Node M J E) (q : P)
    (hs : ∃ i, a.CanSplit M J E q i) : SIndex :=
  wellFounded_lt.min {i | a.CanSplit M J E q i} hs

theorem Node.firstSplit_mem (a : Node M J E) (q : P)
    (hs : ∃ i, a.CanSplit M J E q i) :
    a.CanSplit M J E q (a.firstSplit M J E q hs) :=
  wellFounded_lt.min_mem {i | a.CanSplit M J E q i} hs

theorem Node.before_firstSplit (a : Node M J E) (q : P)
    (hs : ∃ i, a.CanSplit M J E q i) {i : SIndex}
    (hi : i < a.firstSplit M J E q hs) : ¬ a.CanSplit M J E q i :=
  fun h => wellFounded_lt.not_lt_min _ h hi

theorem Node.oldLabel_lt_firstSplit (a : Node M J E) (q : P) (hq : q ∈ a.active)
    (hs : ∃ i, a.CanSplit M J E q i) (i : (a.label q).dom) :
    i.val < a.firstSplit M J E q hs := by
  by_contra hn
  have hmem := (a.label q).lower (le_of_not_gt hn) i.property
  exact a.not_split_of_label M J E q hq ⟨_,hmem⟩ (a.firstSplit_mem M J E q hs)

/-- The next label records every unique forced earlier bit, and the chosen
possible side at the least genuine split. -/
noncomputable def Node.nextLabel (a : Node M J E) (q : P) (hq : q ∈ a.active)
    (hs : ∃ i, a.CanSplit M J E q i) (v : Bool) : Label where
  dom := Iic (a.firstSplit M J E q hs)
  lower := fun _ _ h hk => h.trans hk
  bit i := if h : i.val < a.firstSplit M J E q hs then
      (a.forced_below M J E q hq i.val (a.before_firstSplit M J E q hs h)).choose
    else v

theorem Node.nextLabel_extends (a : Node M J E) (q : P) (hq : q ∈ a.active)
    (hs : ∃ i, a.CanSplit M J E q i) (v : Bool) :
    (a.nextLabel M J E q hq hs v).Extends (a.label q) := by
  classical
  refine ⟨fun i hi => (a.oldLabel_lt_firstSplit M J E q hq hs ⟨i,hi⟩).le,?_⟩
  intro i
  have hi := a.oldLabel_lt_firstSplit M J E q hq hs i
  simp only [nextLabel, dite_eq_left hi]
  exact forced_side_unique M J q a.positive (a.range_contains q hq) (E i.val)
    (a.forced_below M J E q hq i.val (a.before_firstSplit M J E q hs hi)).choose_spec
    (a.labelled q hq i)

noncomputable def Node.split (a : Node M J E) (q : P) (hq : q ∈ a.active)
    (hs : ∃ i, a.CanSplit M J E q i) (v : Bool) : Node M J E := by
  classical
  let U := M.repr q '' side (E (a.firstSplit M J E q hs)) v
  let c := a.cut M J E U (a.firstSplit_mem M J E q hs v)
  refine { c with
    label := fun p => if p = q then a.nextLabel M J E q hq hs v else a.label p
    bounded := ?_
    labelled := ?_ }
  · intro p
    by_cases hp : p = q
    · exact Or.inr ⟨a.firstSplit M J E q hs,by simp [hp,nextLabel]⟩
    · simpa [hp] using a.bounded p
  · intro p hp
    by_cases he : p = q
    · subst p
      have hLabel : (if q = q then a.nextLabel M J E q hq hs v else a.label q) =
          a.nextLabel M J E q hq hs v := ite_eq_left rfl
      rw [hLabel]
      intro i
      have hi : i.val ≤ a.firstSplit M J E q hs := i.property
      rcases hi.eq_or_lt with he|he
      · have hbit : (a.nextLabel M J E q hq hs v).bit i = v := by
          simp [nextLabel,he]
        rw [hbit,he]
        exact forced_cut J
      · change Forced J c.mask (M.repr q '' side (E i.val) ((a.nextLabel M J E q hq hs v).bit i))
        simp only [nextLabel,dite_eq_left he]
        exact forced_mono J inter_subset_left
          (a.forced_below M J E q hq i.val (a.before_firstSplit M J E q hs he)).choose_spec
    · have hLabel : (if p = q then a.nextLabel M J E q hq hs v else a.label p) =
          a.label p := ite_eq_right he
      rw [hLabel]
      exact c.labelled p hp

theorem Node.split_strengthens (a : Node M J E) (q : P) (hq : q ∈ a.active)
    (hs : ∃ i, a.CanSplit M J E q i) (v : Bool) :
    Node.Strengthens M J E (a.split M J E q hq hs v) a := by
  classical
  refine ⟨inter_subset_left,Subset.rfl,?_⟩
  intro p hp
  by_cases he : p = q
  · subst p
    simpa [split] using a.nextLabel_extends M J E q hq hs v
  · simpa [split,he] using Label.extends_refl (a.label p)


theorem Node.split_label (a : Node M J E) (q : P) (hq : q ∈ a.active)
    (hs : ∃ i, a.CanSplit M J E q i) (v : Bool) :
    (a.split M J E q hq hs v).label q = a.nextLabel M J E q hq hs v := by
  classical
  simp [split]

theorem Node.split_active (a : Node M J E) (q : P) (hq : q ∈ a.active)
    (hs : ∃ i, a.CanSplit M J E q i) (v : Bool) :
    (a.split M J E q hq hs v).active = a.active := rfl

theorem Node.nextLabel_at_split (a : Node M J E) (q : P) (hq : q ∈ a.active)
    (hs : ∃ i, a.CanSplit M J E q i) (v : Bool) :
    (a.nextLabel M J E q hq hs v).bit ⟨a.firstSplit M J E q hs,by change a.firstSplit M J E q hs ≤ a.firstSplit M J E q hs; exact le_rfl⟩ = v := by
  simp [nextLabel]

/-- Two descendant nodes sharing an active map can be made to carry
incompatible labels on that map. Other active labels are preserved. -/
theorem Node.split_pair (a b : Node M J E) (q : P) (ha : q ∈ a.active) (hb : q ∈ b.active)
    (hsa : ∃ i, a.CanSplit M J E q i) (hsb : ∃ i, b.CanSplit M J E q i) :
    ∃ a' b' : Node M J E, a'.Strengthens M J E a ∧ b'.Strengthens M J E b ∧
      a'.active = a.active ∧ b'.active = b.active ∧
      (a'.label q).Incompatible (b'.label q) := by
  suffices helper : ∀ a b : Node M J E, ∀ ha : q ∈ a.active, ∀ hb : q ∈ b.active,
      ∀ hsa : ∃ i, a.CanSplit M J E q i, ∀ hsb : ∃ i, b.CanSplit M J E q i,
      a.firstSplit M J E q hsa ≤ b.firstSplit M J E q hsb →
      ∃ a' b' : Node M J E, a'.Strengthens M J E a ∧ b'.Strengthens M J E b ∧
        a'.active = a.active ∧ b'.active = b.active ∧
        (a'.label q).Incompatible (b'.label q) by
    rcases le_total (a.firstSplit M J E q hsa) (b.firstSplit M J E q hsb) with h|h
    · exact helper a b ha hb hsa hsb h
    · obtain ⟨b',a',h₁,h₂,h₃,h₄,hi⟩ := helper b a hb ha hsb hsa h
      exact ⟨a',b',h₂,h₁,h₄,h₃,Label.incompatible_symm hi⟩
  intro a b ha hb hsa hsb hle
  let i := a.firstSplit M J E q hsa
  let v : Bool := (b.nextLabel M J E q hb hsb false).bit ⟨i,hle⟩
  let a' := a.split M J E q ha hsa (!v)
  let b' := b.split M J E q hb hsb false
  refine ⟨a',b',a.split_strengthens M J E q ha hsa (!v),
    b.split_strengthens M J E q hb hsb false,rfl,rfl,?_⟩
  change ((a.split M J E q ha hsa (!v)).label q).Incompatible
    ((b.split M J E q hb hsb false).label q)
  rw [a.split_label M J E q ha hsa,b.split_label M J E q hb hsb]
  refine ⟨⟨i,by change i ≤ i; exact le_rfl⟩,⟨i,hle⟩,rfl,?_⟩
  rw [a.nextLabel_at_split M J E q ha hsa]
  change (!v) ≠ v
  cases v <;> decide


/-- Finitely many pair comparisons at a level can be realized together.
The set of active maps is unchanged, so the list of comparisons is fixed
before the finite recursion. -/
theorem separate_finite_layer {I : Type} (a : I → Node M J E)
    (hSplit : ∀ (n : Node M J E) q, q ∈ n.active → ∃ i, n.CanSplit M J E q i)
    (T : Set (I × I × P)) (hT : T.Finite)
    (hvalid : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.2.2 ∈ (a t.1).active ∧ t.2.2 ∈ (a t.2.1).active) :
    ∃ b : I → Node M J E,
      (∀ i, (b i).Strengthens M J E (a i)) ∧
      (∀ i, (b i).active = (a i).active) ∧
      ∀ t ∈ T, ((b t.1).label t.2.2).Incompatible ((b t.2.1).label t.2.2) := by
  classical
  induction T,hT using Set.Finite.induction_on with
  | empty =>
    exact ⟨a,fun _ => Node.strengthens_refl M J E _,fun _ => rfl,by simp⟩
  | @insert t T ht hT ih =>
    obtain ⟨b,hb,hba,hsep⟩ := ih (fun t hm => hvalid t (mem_insert_of_mem _ hm))
    have ht' := hvalid t (mem_insert _ _)
    obtain ⟨c,d,hc,hd,hac,had,hi⟩ := Node.split_pair M J E (b t.1) (b t.2.1) t.2.2
      (by rw [hba]; exact ht'.2.1) (by rw [hba]; exact ht'.2.2)
      (hSplit (b t.1) t.2.2 (by rw [hba]; exact ht'.2.1))
      (hSplit (b t.2.1) t.2.2 (by rw [hba]; exact ht'.2.2))
    let e (i : I) := if i = t.1 then c else if i = t.2.1 then d else b i
    have hep (i : I) : (e i).Strengthens M J E (b i) := by
      by_cases h : i = t.1
      · subst i
        simp [e,hc]
      · by_cases h' : i = t.2.1
        · subst i
          simp [e,h,hd]
        · simpa [e,h,h'] using Node.strengthens_refl M J E (b i)
    have heq (i : I) : (e i).active = (b i).active := by
      by_cases h : i = t.1
      · subst i
        simp [e,hac]
      · by_cases h' : i = t.2.1
        · subst i
          simp [e,h,had]
        · simp [e,h,h']
    refine ⟨e,fun i => Node.strengthens_trans M J E (hep i) (hb i),
      fun i => (heq i).trans (hba i),?_⟩
    intro z hz
    rcases mem_insert_iff.mp hz with rfl|hz
    · simpa [e,ht'.1.symm] using hi
    · have hv := hvalid z (mem_insert_of_mem _ hz)
      exact Label.incompatible_of_extends (hsep z hz)
        ((hep z.1).2.2 _ (by rw [hba]; exact hv.2.1))
        ((hep z.2.1).2.2 _ (by rw [hba]; exact hv.2.2))

theorem separate_layer {I : Type} [Finite I] (a : I → Node M J E)
    (ha : ∀ i, (a i).active.Finite)
    (hSplit : ∀ (n : Node M J E) q, q ∈ n.active → ∃ i, n.CanSplit M J E q i) :
    ∃ b : I → Node M J E, (∀ i, (b i).Strengthens M J E (a i)) ∧
      (∀ i, (b i).active = (a i).active) ∧
      ∀ i j, i ≠ j → ∀ q ∈ (b i).active, q ∈ (b j).active →
        ((b i).label q).Incompatible ((b j).label q) := by
  classical
  let T := {t : I × I × P | t.1 ≠ t.2.1 ∧ t.2.2 ∈ (a t.1).active ∧ t.2.2 ∈ (a t.2.1).active}
  have hU : (⋃ i, (a i).active).Finite :=
    Set.finite_iUnion ha
  have hT : T.Finite := (finite_univ.prod (finite_univ.prod hU)).subset (by
    intro t ht
    exact ⟨mem_univ _,mem_univ _,mem_iUnion.mpr ⟨t.1,ht.2.1⟩⟩)
  obtain ⟨b,hb,hba,hsep⟩ := separate_finite_layer M J E a hSplit T hT (fun _ ht => ht)
  refine ⟨b,hb,hba,fun i j hij q hq hq' => hsep (i,j,q) ?_⟩
  exact ⟨hij,by rwa [← hba i],by rwa [← hba j]⟩

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
