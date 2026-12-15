import Thinning

/-! Ordinal maps obtained from nested Σ₁ hulls of a J level. All domains,
collapses and transition graphs are sets of the original model. -/
noncomputable section
namespace InfinitaryCombinatorics.Jensen.Transitions
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
variable {X Y Z B C D F G H α β γ δ p q r : M.Domain}

theorem value_unique (hf : Fn0_d X B F) {a x y : M.Domain}
    (hx : Rd_entry_d a x F) (hy : Rd_entry_d a y F) : x = y :=
  hf.2.2 a (hf.bound_l hx).1 x (hf.bound_l hx).2 y (hf.bound_l hy).2 hx hy

/-- A member of a collapsed ordinal comes from an actual member
of the ordinal in the original hull. -/
theorem pull (hf : Mc_iso_d X B F) (ht : M.TransitiveSet B)
    (hα : Rd_entry_d α β F) {x : M.Domain} (hx : M.mem x β) :
    ∃ a, M.mem a α ∧ Rd_entry_d a x F := by
  obtain ⟨a,ha⟩ := hf.onto x (ht β (hf.function.bound_l hα).2 x hx)
  exact ⟨a,(hf.member _ _ _ _ ha hα).mpr hx,ha⟩

theorem transitive_image (hf : Mc_iso_d X B F) (ht : M.TransitiveSet B)
    (hα : Rd_entry_d α β F) (ho : M.TransitiveSet α) : M.TransitiveSet β := by
  intro x hx y hy
  obtain ⟨a,ha,ha'⟩ := pull hf ht hα hx
  obtain ⟨b,hb,hb'⟩ := pull hf ht ha' hy
  exact (hf.member _ _ _ _ hb' hα).mp (ho _ ha _ hb)

theorem ordinal_image (h : M.Models KP) (hf : Mc_iso_d X B F) (ht : M.TransitiveSet B)
    (hα : Rd_entry_d α β F) (ho : M.IsOrdinal α) : M.IsOrdinal β := by
  refine (KP.ord0_iff_l h).mp ⟨transitive_image hf ht hα ho.transitive,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,ha'⟩ := pull hf ht hα hx
    exact transitive_image hf ht ha' (ho.mem ha).transitive
  · intro x hx y hy
    obtain ⟨a,ha,ha'⟩ := pull hf ht hα hx
    obtain ⟨b,hb,hb'⟩ := pull hf ht hα hy
    rcases ((KP.ord0_iff_l h).mpr ho).2.2 a ha b hb with rfl | hab | hba
    · exact .inl (value_unique hf.function ha' hb')
    · exact .inr (.inl ((hf.member _ _ _ _ ha' hb').mp hab))
    · exact .inr (.inr ((hf.member _ _ _ _ hb' ha').mp hba))

def Link (F G x y : M.Domain) : Prop :=
  ∃ a, Rd_entry_d a x F ∧ Rd_entry_d a y G

def MapOn (β γ F G p : M.Domain) : Prop :=
  Fn0_d β γ p ∧ ∀ x y, Rd_entry_d x y p ↔ M.mem x β ∧ Link F G x y

def Increasing (p : M.Domain) : Prop :=
  ∀ x y z w, Rd_entry_d x z p → Rd_entry_d y w p → (M.mem x y ↔ M.mem z w)

def link_m {n} (F G x y : Term n) : Formula 1 n :=
  .existsE (.conj (rd_entry0_m .newest x.weaken F.weaken)
    (rd_entry0_m .newest y.weaken G.weaken))
derive_free_closed link_m

theorem link_sat (he : Extensional M) {n} (ρ : Env M n) (F G x y : Term n) :
    Formula.satisfies ρ (link_m F G x y) ↔ Link (F.eval ρ) (G.eval ρ) (x.eval ρ) (y.eval ρ) := by
  simp only [link_m,Link,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    rd_entry0_sat_l he,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

theorem transition (h : M.Models ZF) (hf : Mc_iso_d X B F) (ht : M.TransitiveSet B)
    (hg : Mc_iso_d Y C G) (hxy : M.MemberSubset X Y)
    (hβ : Rd_entry_d α β F) (hγ : Rd_entry_d α γ G) :
    ∃ p, MapOn β γ F G p := by
  let φ : BinarySchema 2 := {code := closedₛ link_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => G),fun _ => F⟩
  have sat (x y) : φ.denote ρ x y ↔ Link F G x y := by
    simp only [φ,BinarySchema.read_open,link_sat h.1]
    rfl
  obtain ⟨p,hp,he⟩ := ZF.exists_setFunctionFromTo_of_denote h (kp_pair_l (ZF.modelsKP h))
    φ ρ (source := β) (target := γ)
    (by
      intro x hx
      obtain ⟨a,_,ha⟩ := pull hf ht hβ hx
      obtain ⟨y,_,hy⟩ := hg.function.2.1 a (hxy _ (hf.function.bound_l ha).1)
      exact ⟨y,(sat _ _).mpr ⟨a,ha,hy⟩⟩)
    (by
      intro x _ y z hy hz
      obtain ⟨a,ha,ha'⟩ := (sat _ _).mp hy
      obtain ⟨b,hb,hb'⟩ := (sat _ _).mp hz
      obtain rfl := hf.injective _ _ _ ha hb
      exact value_unique hg.function ha' hb')
    (by
      intro x y hx hy
      obtain ⟨a,ha,ha'⟩ := (sat _ _).mp hy
      exact (hg.member _ _ _ _ ha' hγ).mp ((hf.member _ _ _ _ ha hβ).mpr hx))
  exact ⟨p,fn0_of_function_l (ZF.modelsKP h) hp,fun x y =>
    (he x y).trans (and_congr_right fun _ => sat x y)⟩

theorem increasing (hf : Mc_iso_d X B F) (hg : Mc_iso_d Y C G)
    (hp : MapOn β γ F G p) : Increasing p := by
  intro x y z w hx hy
  obtain ⟨_,a,ha,ha'⟩ := (hp.2 _ _).mp hx
  obtain ⟨_,b,hb,hb'⟩ := (hp.2 _ _).mp hy
  exact (hf.member _ _ _ _ ha hb).symm.trans (hg.member _ _ _ _ ha' hb')

theorem triangle (hf : Mc_iso_d X B F) (hg : Mc_iso_d Y C G) (hp : MapOn β γ F G p)
    (hq : MapOn γ δ G H q) (hr : MapOn β δ F H r) (x z : M.Domain) :
    Rd_entry_d x z r ↔ ∃ y, Rd_entry_d x y p ∧ Rd_entry_d y z q := by
  constructor
  · intro hx
    obtain ⟨hxb,a,ha,ha'⟩ := (hr.2 _ _).mp hx
    obtain ⟨y,hy,hxy⟩ := hp.1.2.1 x hxb
    obtain ⟨_,b,hb,hb'⟩ := (hp.2 _ _).mp hxy
    -- The common source has a unique inverse under the first collapse.
    obtain rfl := hf.injective _ _ _ ha hb
    exact ⟨y,hxy,(hq.2 _ _).mpr ⟨hy,a,hb',ha'⟩⟩
  · rintro ⟨y,hxy,hyz⟩
    obtain ⟨hx,a,ha,ha'⟩ := (hp.2 _ _).mp hxy
    obtain ⟨_,b,hb,hb'⟩ := (hq.2 _ _).mp hyz
    obtain rfl := hg.injective _ _ _ ha' hb
    exact (hr.2 _ _).mpr ⟨hx,a,ha,hb'⟩

theorem nested_hulls (h : M.Models ZF) {u U : M.Domain}
    (hu : J_d u U) (sx : S1_sub_d X U) (sy : S1_sub_d Y U) (hxy : M.MemberSubset X Y)
    (ho : M.IsOrdinal α) (hx : M.mem α X) {s : M.Domain}
    (hs : M.TransitiveSet s) (hsx : M.MemberSubset s X) (hsa : M.MemberSubset s α) :
    ∃ b B F c C G β γ p, J_d b B ∧ J_d c C ∧ Mc_iso_d X B F ∧ Mc_iso_d Y C G ∧
      Rd_entry_d α β F ∧ Rd_entry_d α γ G ∧ M.IsOrdinal β ∧ M.IsOrdinal γ ∧
      MapOn β γ F G p ∧ Increasing p ∧ ∀ t, M.mem t s → Rd_entry_d t t p := by
  let hM := ZF.models_kpi_l h
  obtain ⟨b,B,F,hb,hf,_,fx⟩ := jc_bounded_condensation_l hM hu.1 hu.2 sx
  obtain ⟨c,C,G,hc,hg,_,fy⟩ := jc_bounded_condensation_l hM hu.1 hu.2 sy
  obtain ⟨β,_,hβ⟩ := hf.function.2.1 α hx
  obtain ⟨γ,_,hγ⟩ := hg.function.2.1 α (hxy _ hx)
  have ht := jh_value_transitive_l hM hb.2
  obtain ⟨p,hp⟩ := transition h hf ht hg hxy hβ hγ
  refine ⟨b,B,F,c,C,G,β,γ,p,hb,hc,hf,hg,hβ,hγ,
    ordinal_image (ZF.modelsKP h) hf ht hβ ho,
    ordinal_image (ZF.modelsKP h) hg (jh_value_transitive_l hM hc.2) hγ ho,
    hp,increasing hf hg hp,fun t ht => ?_⟩
  have tx := fx s hs hsx t (hsx t ht) (hs t ht)
  have ty := fy s hs (fun z hz => hxy z (hsx z hz)) t (hxy t (hsx t ht)) (hs t ht)
  exact (hp.2 _ _).mpr ⟨(hf.member _ _ _ _ tx hβ).mp (hsa t ht),t,tx,ty⟩

/-! Object-language forms of the collapse and transition conditions. -/
def iso_m {n} (X B F : Term n) : Formula 1 n :=
  .conj (fn0_m X B F) <| .conj
    (.forallE <| .forallE <| .forallE <|
      .imp (rd_entry0_m (.bound 2) .newest F.weaken.weaken.weaken) <|
      .imp (rd_entry0_m (.bound 1) .newest F.weaken.weaken.weaken) <|
        Formula.extensionalEq (.bound 2) (.bound 1)) <| .conj
    (Formula.forallMem B (.existsE (rd_entry0_m .newest (.bound 1) F.weaken.weaken))) <|
    .forallE <| .forallE <| .forallE <| .forallE <|
      .imp (rd_entry0_m (.bound 3) (.bound 1) F.weaken.weaken.weaken.weaken) <|
      .imp (rd_entry0_m (.bound 2) .newest F.weaken.weaken.weaken.weaken) <|
        .iff (.mem (.bound 3) (.bound 2)) (.mem (.bound 1) .newest)
derive_free_closed iso_m

theorem iso_sat (he : Extensional M) {n} (ρ : Env M n) (X B F : Term n) :
    Formula.satisfies ρ (iso_m X B F) ↔ Mc_iso_d (X.eval ρ) (B.eval ρ) (F.eval ρ) := by
  simp only [iso_m,Formula.satisfies_conj_iff,fn0_sat_l he,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,Formula.satisfies_extensionalEq_iff_eq he,
    Formula.satisfies_forallMem_iff,Formula.satisfies_exists_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,rd_entry0_sat_l he,Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  exact ⟨fun ⟨hf,hi,ho,hm⟩ => ⟨⟨hf,ho,hm⟩,hi⟩,
    fun h => ⟨h.function,h.injective,h.onto,h.member⟩⟩

def map_m {n} (b c F G p : Term n) : Formula 1 n :=
  .conj (fn0_m b c p) <| .forallE <| .forallE <|
    .iff (rd_entry0_m (.bound 1) .newest p.weaken.weaken)
      (.conj (.mem (.bound 1) b.weaken.weaken)
        (link_m F.weaken.weaken G.weaken.weaken (.bound 1) .newest))
derive_free_closed map_m

def inc_m {n} (p : Term n) : Formula 1 n :=
  .forallE <| .forallE <| .forallE <| .forallE <|
    .imp (rd_entry0_m (.bound 3) (.bound 1) p.weaken.weaken.weaken.weaken) <|
    .imp (rd_entry0_m (.bound 2) .newest p.weaken.weaken.weaken.weaken) <|
      .iff (.mem (.bound 3) (.bound 2)) (.mem (.bound 1) .newest)
derive_free_closed inc_m

theorem map_sat (he : Extensional M) {n} (ρ : Env M n) (b c F G p : Term n) :
    Formula.satisfies ρ (map_m b c F G p) ↔
      MapOn (b.eval ρ) (c.eval ρ) (F.eval ρ) (G.eval ρ) (p.eval ρ) := by
  simp only [map_m,MapOn,Formula.satisfies_conj_iff,fn0_sat_l he,Formula.satisfies_forall_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l he,link_sat he,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

theorem inc_sat (he : Extensional M) {n} (ρ : Env M n) (p : Term n) :
    Formula.satisfies ρ (inc_m p) ↔ Increasing (p.eval ρ) := by
  simp only [inc_m,Increasing,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l he,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

-- Bound variables, from outermost to innermost, are X B F Y C G α β γ.
def transition_m : Formula 1 0 :=
  .forallE <| .forallE <| .forallE <| .forallE <| .forallE <| .forallE <|
  .forallE <| .forallE <| .forallE <|
  .imp (iso_m (.bound 8) (.bound 7) (.bound 6)) <|
  .imp (iso_m (.bound 5) (.bound 4) (.bound 3)) <|
  .imp (Formula.isTransitive (.bound 7)) <|
  .imp (Formula.isTransitive (.bound 4)) <|
  .imp (Formula.subset (.bound 8) (.bound 5)) <|
  .imp (Formula.isOrdinal (.bound 2)) <|
  .imp (rd_entry0_m (.bound 2) (.bound 1) (.bound 6)) <|
  .imp (rd_entry0_m (.bound 2) .newest (.bound 3)) <|
    .conj (Formula.isOrdinal (.bound 1)) <| .conj (Formula.isOrdinal .newest) <|
    .existsE <| .conj (map_m (.bound 2) (.bound 1) (.bound 7) (.bound 4) .newest)
      (inc_m .newest)
derive_free_closed transition_m

def transitionSentence : Sentence := ⟨transition_m,transition_m_freeClosed⟩

theorem transition_models (h : M.Models ZF) : M.SatisfiesSentence transitionSentence := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  change Formula.satisfies _ transition_m
  simp only [transition_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    iso_sat h.1,Formula.satisfies_isTransitive_iff,Formula.satisfies_subset_iff,
    Formula.satisfies_isOrdinal_iff,rd_entry0_sat_l h.1,Formula.satisfies_conj_iff,
    Formula.satisfies_exists_iff,map_sat h.1,inc_sat h.1]
  intro X B F Y C G α β γ hf hg hb hc hxy ho hβ hγ
  obtain ⟨p,hp⟩ := transition h hf hb hg hxy hβ hγ
  exact ⟨ordinal_image (ZF.modelsKP h) hf hb hβ ho,ordinal_image (ZF.modelsKP h) hg hc hγ ho,
    p,hp,increasing hf hg hp⟩

theorem transition_derives : Derives ZF transitionSentence :=
  of_models .extensionality fun _ => transition_models

theorem transition_in_L_derives : Derives ZF (Thinning.inL transitionSentence) :=
  Thinning.relativize _ fun _ => transition_models

end InfinitaryCombinatorics.Jensen.Transitions
