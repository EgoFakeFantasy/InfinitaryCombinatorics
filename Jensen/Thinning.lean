import Jensen

/-! The order-type reduction in the S₀ construction of Schimmerling and
Zeman, Characterization of square in core models, §3, Lemma 3.6.
Work in an arbitrary structure. B is the preliminary closed set and the
internal relation H(y,ξ) codes containment of the ξ-hull in the range at y.
A point is retained when the least omitted index sets a strict record. -/
noncomputable section
namespace InfinitaryCombinatorics.Jensen.Thinning
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} {κ τ B H a b i j : M.Domain}

def Label (κ H a i : M.Domain) : Prop :=
  M.mem i κ ∧ ¬ Rd_entry_d a i H ∧ ∀ j, M.mem j i → Rd_entry_d a j H

def Record (κ B H a : M.Domain) : Prop :=
  ∃ i, Label κ H a i ∧ ∀ b, M.mem b a → M.mem b B →
    ∃ j, M.mem j i ∧ ¬ Rd_entry_d b j H

def label_m {d} (k h a i : Term d) : Formula 1 d :=
  .conj (.mem i k) (.conj (.neg (rd_entry0_m a i h))
    (Formula.forallMem i (rd_entry0_m a.weaken .newest h.weaken)))
derive_free_closed label_m

theorem label_sat (he : Extensional M) {d} (ρ : Env M d) (k h a i : Term d) :
    Formula.satisfies ρ (label_m k h a i) ↔ Label (k.eval ρ) (h.eval ρ) (a.eval ρ) (i.eval ρ) := by
  simp only [label_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_neg_iff,rd_entry0_sat_l he,Formula.satisfies_forallMem_iff,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

def recordSchema : UnarySchema 3 where
  code := closedₛ .existsE (.conj (label_m (.bound 2) (.bound 4) (.bound 1) .newest)
    (Formula.forallMem (.bound 1) (.imp (.mem .newest (.bound 4))
      (Formula.existsMem (.bound 1) (.neg (rd_entry0_m (.bound 1) .newest (.bound 6)))))))

theorem records (h : M.Models ZF) (κ B H : M.Domain) :
    ∃ C, ∀ a, M.mem a C ↔ M.mem a B ∧ Record κ B H a := by
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases B (fun _ => H)),fun _ => κ⟩
  obtain ⟨C,hC⟩ := ZF.separation_exists_d h recordSchema ρ B
  refine ⟨C,fun a => ?_⟩
  rw [hC]
  simp only [recordSchema, UnarySchema.read_open, Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    label_sat h.1, Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_existsMem_iff,Formula.satisfies_neg_iff,rd_entry0_sat_l h.1,
    Formula.satisfies_mem_iff]
  rfl

structure Row (κ τ B H : M.Domain) : Prop where
  height : M.IsOrdinal τ
  indexOrd : M.IsOrdinal κ
  closed : ClubIn B τ
  nested : ∀ a, M.mem a B → ∀ b, M.mem b B → M.mem a b →
    ∀ i, M.mem i κ → Rd_entry_d a i H → Rd_entry_d b i H
  omitted : ∀ a, M.mem a B → ∃ i, M.mem i κ ∧ ¬ Rd_entry_d a i H
  covered : ∀ i, M.mem i κ → ∃ a, M.mem a B ∧ Rd_entry_d a i H

theorem least_missing (h : M.Models ZF) (r : Row κ τ B H) (ha : M.mem a B) :
    ∃ i, Label κ H a i := by
  let φ : UnarySchema 2 := {code := closedₛ .neg (rd_entry0_m (.bound 1) .newest (.bound 2))}
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => H),fun _ => a⟩
  obtain ⟨s,hs⟩ := ZF.separation_exists_d h φ ρ κ
  have he (x) : M.mem x s ↔ M.mem x κ ∧ ¬ Rd_entry_d a x H := by
    rw [hs]
    simp only [φ,UnarySchema.read_open,Formula.satisfies_neg_iff,rd_entry0_sat_l h.1]
    rfl
  obtain ⟨t,ht⟩ := r.omitted a ha
  obtain ⟨i,hi,hm⟩ := KP.mem_minimal_exists_d (ZF.modelsKP h) ⟨t,(he t).mpr ht⟩
  obtain ⟨hk,hn⟩ := (he i).mp hi
  exact ⟨i,hk,hn,fun j hj => Classical.byContradiction fun hu =>
    hm j ((he j).mpr ⟨r.indexOrd.transitive i hk j hj,hu⟩) hj⟩

theorem Label.unique (h : M.Models ZF) (hk : M.IsOrdinal κ)
    (hi : Label κ H a i) (hj : Label κ H a j) : i = j := by
  rcases hk.wellOrder.linear.compare i hi.1 j hj.1 with he | he | he
  · exact h.1.eq_of_same_members _ _ he
  · exact (hi.2.1 (hj.2.2 _ he)).elim
  · exact (hj.2.1 (hi.2.2 _ he)).elim

theorem Label.lt_of_entry (h : M.Models ZF) (hk : M.IsOrdinal κ)
    (hi : Label κ H a i) (hj : Label κ H b j) (he : Rd_entry_d b i H)
    (hm : ∀ t, M.mem t i → Rd_entry_d b t H) : M.mem i j := by
  rcases hk.wellOrder.linear.compare i hi.1 j hj.1 with eq | lt | gt
  · exact (hj.2.1 ((h.1.eq_of_same_members _ _ eq) ▸ he)).elim
  · exact lt
  · exact (hj.2.1 (hm _ gt)).elim

theorem first_capture (h : M.Models ZF) (r : Row κ τ B H) (hi : M.mem i κ) :
    ∃ a, M.mem a B ∧ Rd_entry_d a i H ∧ ∀ b, M.mem b B → M.mem b a → ¬ Rd_entry_d b i H := by
  let φ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  let ρ : Env M 2 := ⟨Fin.cases i (fun _ => H),fun _ => i⟩
  obtain ⟨s,hs⟩ := ZF.separation_exists_d h φ ρ B
  have he (x) : M.mem x s ↔ M.mem x B ∧ Rd_entry_d x i H := by
    rw [hs]
    simp only [φ,UnarySchema.read_open,rd_entry0_sat_l h.1]
    rfl
  obtain ⟨t,ht⟩ := r.covered i hi
  obtain ⟨a,ha,hm⟩ := KP.mem_minimal_exists_d (ZF.modelsKP h) ⟨t,(he t).mpr ht⟩
  exact ⟨a,((he a).mp ha).1,((he a).mp ha).2,fun b hb hba he' =>
    hm b ((he b).mpr ⟨hb,he'⟩) hba⟩

theorem record_cofinal (h : M.Models ZF) (r : Row κ τ B H) {C : M.Domain}
    (hc : ∀ a, M.mem a C ↔ M.mem a B ∧ Record κ B H a) : CofinalIn C τ := by
  intro t ht
  obtain ⟨a,ha,ha',hta⟩ := r.closed.2.1 t ht
  obtain ⟨i,hi⟩ := least_missing h r ha'
  obtain ⟨b,hb,he,hm⟩ := first_capture h r hi.1
  have hab : M.mem a b := by
    rcases r.height.wellOrder.linear.compare a ha b (r.closed.1 _ hb) with eq | lt | gt
    · exact (hi.2.1 ((h.1.eq_of_same_members _ _ eq).symm ▸ he)).elim
    · exact lt
    · exact (hi.2.1 (r.nested _ hb _ ha' gt _ hi.1 he)).elim
  obtain ⟨j,hj⟩ := least_missing h r hb
  have hij := hi.lt_of_entry h r.indexOrd hj he fun k hk =>
    r.nested _ ha' _ hb hab _ (r.indexOrd.transitive _ hi.1 _ hk) (hi.2.2 _ hk)
  exact ⟨b,r.closed.1 _ hb,(hc b).mpr ⟨hb,j,hj,fun y hy hy' => ⟨i,hij,hm y hy' hy⟩⟩,
    (r.height.mem (r.closed.1 _ hb)).transitive a hab t hta⟩

theorem label_strict (h : M.Models ZF) (hk : M.IsOrdinal κ)
    (ha : M.mem a B) (hab : M.mem a b) (hi : Label κ H a i) (hj : Label κ H b j)
    (hr : Record κ B H b) : M.mem i j := by
  obtain ⟨l,hl,hr⟩ := hr
  have eq := hl.unique h hk hj
  subst l
  obtain ⟨k,hk',hn⟩ := hr a hab ha
  rcases hk.wellOrder.linear.compare i hi.1 k (hk.transitive _ hj.1 _ hk') with he | lt | gt
  · exact (h.1.eq_of_same_members _ _ he).symm ▸ hk'
  · exact (hk.mem hj.1).transitive k hk' i lt
  · exact (hn (hi.2.2 _ gt)).elim

theorem record_closed (h : M.Models ZF) (r : Row κ τ B H) {C : M.Domain}
    (hc : ∀ a, M.mem a C ↔ M.mem a B ∧ Record κ B H a) : ClubIn C τ := by
  refine ⟨fun x hx => r.closed.1 x ((hc x).mp hx).1,record_cofinal h r hc,?_⟩
  intro a ha he hu
  have hb : M.mem a B := r.closed.2.2 a ha he (by
    intro t ht
    obtain ⟨y,hy,hy',hty⟩ := hu t ht
    exact ⟨y,hy,((hc y).mp hy').1,hty⟩)
  obtain ⟨i,hi⟩ := least_missing h r hb
  refine (hc a).mpr ⟨hb,i,hi,?_⟩
  intro b hba hb'
  obtain ⟨y,hy,hy',hby⟩ := hu b hba
  obtain ⟨hyB,j,hj,hm⟩ := (hc y).mp hy'
  obtain ⟨k,hk,hmiss⟩ := hm b hby hb'
  refine ⟨k,?_,hmiss⟩
  rcases r.indexOrd.wellOrder.linear.compare j hj.1 i hi.1 with eq | lt | gt
  · exact (h.1.eq_of_same_members _ _ eq) ▸ hk
  · exact (r.indexOrd.mem hi.1).transitive j lt k hk
  · exact (hi.2.1 (r.nested y hyB a hb hy i hi.1 (hj.2.2 _ gt))).elim

/-- The bound on order type is witnessed by an increasing graph in the
model, not just a comparison of external cardinalities. -/
def Short (κ C : M.Domain) : Prop :=
  ∃ f, Fn0_d C κ f ∧ ∀ a b i j, M.mem a b → Rd_entry_d a i f → Rd_entry_d b j f → M.mem i j

theorem record_short (h : M.Models ZF) (r : Row κ τ B H) {C : M.Domain}
    (hc : ∀ a, M.mem a C ↔ M.mem a B ∧ Record κ B H a) : Short κ C := by
  let φ : BinarySchema 2 := {code := closedₛ label_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => H),fun _ => κ⟩
  have sat (x y) : φ.denote ρ x y ↔ Label κ H x y := by
    simp only [φ,BinarySchema.read_open,label_sat h.1]
    rfl
  obtain ⟨f,hf,hg⟩ := ZF.exists_setFunctionFromTo_of_denote h (kp_pair_l (ZF.modelsKP h))
    φ ρ (source := C) (target := κ)
    (by
      intro x hx
      obtain ⟨y,hy⟩ := least_missing h r ((hc x).mp hx).1
      exact ⟨y,(sat _ _).mpr hy⟩)
    (fun _ _ _ _ h1 h2 => ((sat _ _).mp h1).unique h r.indexOrd ((sat _ _).mp h2))
    (fun _ _ _ h1 => ((sat _ _).mp h1).1)
  refine ⟨f,fn0_of_function_l (ZF.modelsKP h) hf,?_⟩
  intro a b i j hab hi hj
  obtain ⟨ha,h1⟩ := (hg a i).mp hi
  obtain ⟨hb,h2⟩ := (hg b j).mp hj
  exact label_strict h r.indexOrd ((hc a).mp ha).1 hab ((sat _ _).mp h1)
    ((sat _ _).mp h2) ((hc b).mp hb).2

/-- The two transfer laws for range membership. The reverse implication
needs the hull to be contained at the intermediate cut, as in (3.7). -/
def Compatible (κ B H a K : M.Domain) : Prop :=
  ∀ y, M.mem y B → M.mem y a → ∀ i, M.mem i κ →
    (Rd_entry_d y i H → Rd_entry_d y i K) ∧
    (Rd_entry_d a i H → Rd_entry_d y i K → Rd_entry_d y i H)

theorem records_trace (h : M.Models ZF) (r : Row κ τ B H)
    {C D K E : M.Domain} (hc : ∀ x, M.mem x C ↔ M.mem x B ∧ Record κ B H x)
    (hd : ∀ x, M.mem x D ↔ M.mem x E ∧ Record κ E K x)
    (ha : M.mem a C) (he : Trace B a E) (ht : Compatible κ B H a K) : Trace C a D := by
  obtain ⟨haB,hr⟩ := (hc a).mp ha
  obtain ⟨i,hi⟩ := least_missing h r haB
  have ho := r.height.mem (r.closed.1 _ haB)
  have eq (y) (hy : M.mem y B) (hya : M.mem y a) :
      Record κ E K y ↔ Record κ B H y := by
    obtain ⟨j,hj⟩ := least_missing h r hy
    have hji := label_strict h r.indexOrd hy hya hj hi hr
    have hK : Label κ K y j :=
      ⟨hj.1,fun hk => hj.2.1 ((ht y hy hya j hj.1).2 (hi.2.2 _ hji) hk),
        fun k hk => (ht y hy hya k (r.indexOrd.transitive j hj.1 k hk)).1 (hj.2.2 k hk)⟩
    constructor
    · rintro ⟨l,hl,hm⟩
      have eh := hl.unique h r.indexOrd hK
      subst l
      refine ⟨j,hj,fun b hb hb' => ?_⟩
      have hba := ho.transitive y hya b hb
      obtain ⟨k,hk,hn⟩ := hm b hb ((he b).mpr ⟨hb',hba⟩)
      exact ⟨k,hk,fun hk' => hn ((ht b hb' hba k (r.indexOrd.transitive _ hj.1 _ hk)).1 hk')⟩
    · rintro ⟨l,hl,hm⟩
      have eh := hl.unique h r.indexOrd hj
      subst l
      refine ⟨j,hK,fun b hb hb' => ?_⟩
      obtain ⟨hbB,hba⟩ := (he b).mp hb'
      obtain ⟨k,hk,hn⟩ := hm b hb hbB
      have hki := (r.indexOrd.mem hi.1).transitive j hji k hk
      exact ⟨k,hk,fun hk' => hn ((ht b hbB hba k (r.indexOrd.transitive _ hj.1 _ hk)).2
        (hi.2.2 _ hki) hk')⟩
  intro y
  rw [hd,he,hc]
  exact ⟨fun ⟨⟨hy,hya⟩,hy'⟩ => ⟨⟨hy,(eq y hy hya).mp hy'⟩,hya⟩,
    fun ⟨⟨hy,hy'⟩,hya⟩ => ⟨⟨hy,hya⟩,(eq y hy hya).mpr hy'⟩⟩

/-! A closed object-language theorem for the thinning step. -/
def row_m {d} (k t B H : Term d) : Formula 1 d :=
  .conj (Formula.isOrdinal t) (.conj (Formula.isOrdinal k) (.conj (club_m B t)
    (.conj
      (Formula.forallMem B (Formula.forallMem B.weaken
        (.imp (.mem (.bound 1) .newest) (Formula.forallMem k.weaken.weaken
          (.imp (rd_entry0_m (.bound 2) .newest H.weaken.weaken.weaken)
            (rd_entry0_m (.bound 1) .newest H.weaken.weaken.weaken))))))
      (.conj (Formula.forallMem B (Formula.existsMem k.weaken
        (.neg (rd_entry0_m (.bound 1) .newest H.weaken.weaken))))
        (Formula.forallMem k (Formula.existsMem B.weaken
          (rd_entry0_m .newest (.bound 1) H.weaken.weaken)))))))
derive_free_closed row_m

theorem row_sat (he : Extensional M) {d} (ρ : Env M d) (k t b h : Term d) :
    Formula.satisfies ρ (row_m k t b h) ↔ Row (k.eval ρ) (t.eval ρ) (b.eval ρ) (h.eval ρ) := by
  simp only [row_m,Formula.satisfies_conj_iff,Formula.satisfies_isOrdinal_iff,club_sat,
    Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_existsMem_iff,Formula.satisfies_neg_iff,rd_entry0_sat_l he,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  exact ⟨fun ⟨ht,hk,hc,hn,ho,ha⟩ => ⟨ht,hk,hc,hn,ho,ha⟩,
    fun r => ⟨r.height,r.indexOrd,r.closed,r.nested,r.omitted,r.covered⟩⟩

def short_m {d} (k c : Term d) : Formula 1 d :=
  .existsE (.conj (fn0_m c.weaken k.weaken .newest)
    (.forallE (.forallE (.forallE (.forallE (.imp (.mem (.bound 3) (.bound 2))
      (.imp (rd_entry0_m (.bound 3) (.bound 1) (.bound 4))
        (.imp (rd_entry0_m (.bound 2) .newest (.bound 4)) (.mem (.bound 1) .newest)))))))))
derive_free_closed short_m

theorem short_sat (he : Extensional M) {d} (ρ : Env M d) (k c : Term d) :
    Formula.satisfies ρ (short_m k c) ↔ Short (k.eval ρ) (c.eval ρ) := by
  simp only [short_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,fn0_sat_l he,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
    rd_entry0_sat_l he,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

def record_m {d} (k B H a : Term d) : Formula 1 d :=
  .existsE (.conj (label_m k.weaken H.weaken a.weaken .newest)
    (Formula.forallMem a.weaken (.imp (.mem .newest B.weaken.weaken)
      (Formula.existsMem (.bound 1)
        (.neg (rd_entry0_m (.bound 1) .newest H.weaken.weaken.weaken))))))
derive_free_closed record_m

theorem record_sat (he : Extensional M) {d} (ρ : Env M d) (k B H a : Term d) :
    Formula.satisfies ρ (record_m k B H a) ↔
      Record (k.eval ρ) (B.eval ρ) (H.eval ρ) (a.eval ρ) := by
  simp only [record_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    label_sat he,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_existsMem_iff,
    Formula.satisfies_neg_iff,rd_entry0_sat_l he,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

def thinning_m : Formula 1 0 :=
  .forallE (.forallE (.forallE (.forallE
    (.imp (row_m (.bound 3) (.bound 2) (.bound 1) .newest)
      (.existsE (.conj (club_m .newest (.bound 3))
        (.conj (short_m (.bound 4) .newest)
          (.forallE (.iff (.mem .newest (.bound 1))
            (.conj (.mem .newest (.bound 3))
              (record_m (.bound 5) (.bound 3) (.bound 2) .newest)))))))))))
derive_free_closed thinning_m

def thinningSentence : Sentence := ⟨thinning_m,thinning_m_freeClosed⟩

theorem thinning_models (h : M.Models ZF) : M.SatisfiesSentence thinningSentence := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  change Formula.satisfies _ thinning_m
  simp only [thinning_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    row_sat h.1,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,club_sat,short_sat h.1,
    Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,record_sat h.1]
  intro k t b u hr
  obtain ⟨c,hc⟩ := records h k b u
  exact ⟨c,record_closed h hr hc,record_short h hr hc,hc⟩

theorem thinning_derives : Derives ZF thinningSentence :=
  of_models .extensionality fun _ => thinning_models

/-- Transfer a closed ZF proof to the constructible submodel. -/
def inL (s : Sentence) : Sentence :=
  ⟨l_rel_m s.1,l_rel_closed_l _ s.2⟩

theorem relativize (s : Sentence) (hs : ∀ N : Structure.{0}, N.Models ZF → N.SatisfiesSentence s) :
    Derives ZF (inL s) := by
  apply of_models .extensionality
  intro M hZF
  let hM := ZF.models_kpi_l hZF
  let N := l_model_l hM
  have hz := l_model_zfl_l hZF
  let f := fun _ : FreeVarId => Classical.choice N.nonempty
  have h := (Structure.satisfiesSentence_iff N s).mp
    (hs N ⟨hz.1,fun t ht => hz.2 t (.zf ht)⟩) f
  have tr := (l_rel_sat_l hM s.1 ⟨Fin.elim0, f⟩).mp h
  rw [Structure.satisfiesSentence_iff]
  intro g
  exact (Formula.closed_env_l (l_rel_m s.1) (l_rel_closed_l _ s.2)
    (funext fun i => Fin.elim0 i)).mp tr

theorem thinning_in_L_derives : Derives ZF (inL thinningSentence) :=
  relativize _ fun _ => thinning_models

end InfinitaryCombinatorics.Jensen.Thinning
