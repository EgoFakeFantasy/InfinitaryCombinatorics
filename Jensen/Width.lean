import System
import Transitions

/-! Square at an arbitrary internal infinite cardinal. All rows, families,
width witnesses and choice functions belong to the structure. -/
namespace InfinitaryCombinatorics.Jensen.Width
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open Thinning InfinitaryCombinatorics.Jensen.System
universe u
variable {M : Structure.{u}} {κ θ S F G W ω : M.Domain}

/-- All nonzero limit ordinals below θ, including those at or below κ. -/
def Limits (θ S : M.Domain) : Prop := ∀ t, M.mem t S ↔ Acc θ θ t

def Admissible (κ S G t C : M.Domain) : Prop :=
  ClubIn C t ∧ Short κ C ∧ ∀ a, Acc C t a →
    M.mem a S ∧ ∃ B D, Rd_entry_d a B G ∧ M.mem D B ∧ Trace C a D

def Families (h : M.Models ZF) (κ θ S G : M.Domain) : Prop :=
  ∃ P Q, M.IsPowerSetOf P θ ∧ M.IsPowerSetOf Q P ∧ Fn0_d S Q G ∧
    ∀ t A, Rd_entry_d t A G → (∃ C, M.mem C A) ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP h)) A κ ∧
      ∀ C, M.mem C A → Admissible κ S G t C

def wrap_m {n} (F t A : Term n) : Formula 1 n :=
  .existsE <| .conj (rd_entry0_m t.weaken .newest F.weaken)
    (Formula.isSingleton A.weaken .newest)
derive_free_closed wrap_m

theorem wrap_sat (he : Extensional M) {n} (ρ : Env M n) (F t A : Term n) :
    Formula.satisfies ρ (wrap_m F t A) ↔
      ∃ C, Rd_entry_d (t.eval ρ) C (F.eval ρ) ∧ M.IsSingletonOf (A.eval ρ) C := by
  simp only [wrap_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    rd_entry0_sat_l he,Formula.satisfies_isSingleton_iff he,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

theorem singleton_rows (h : M.Models ZF) (hf : Fn0_d S W F) :
    ∃ Q G, M.IsPowerSetOf Q W ∧ Fn0_d S Q G ∧
      ∀ t A, Rd_entry_d t A G → ∀ C, M.mem C A ↔ Rd_entry_d t C F := by
  let φ : BinarySchema 1 := {body := wrap_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have sat (t A) : φ.denote ρ t A ↔ ∃ C, Rd_entry_d t C F ∧ M.IsSingletonOf A C := by
    simp only [φ,BinarySchema.denote,wrap_sat h.1]
    rfl
  obtain ⟨Q,hq⟩ := ZF.exists_powerSet h W
  obtain ⟨G,hg,he⟩ := ZF.exists_setFunctionFromTo_of_denote h (kp_pair_l (ZF.modelsKP h))
    φ ρ (source := S) (target := Q)
    (by
      intro t ht
      obtain ⟨C,_,hc⟩ := hf.2.1 t ht
      obtain ⟨A,ha⟩ := KP.exists_singleton (ZF.modelsKP h) C
      exact ⟨A,(sat t A).mpr ⟨C,hc,ha⟩⟩)
    (by
      intro t _ A B ha hb
      obtain ⟨C,hc,ha⟩ := (sat t A).mp ha
      obtain ⟨D,hd,hb⟩ := (sat t B).mp hb
      obtain rfl := Transitions.value_unique hf hc hd
      exact h.1.eq_of_same_members _ _ fun x => (ha x).trans (hb x).symm)
    (by
      intro t A _ ha
      obtain ⟨C,hc,ha⟩ := (sat t A).mp ha
      exact (hq A).mpr fun x hx => (ha x).mp hx ▸ (hf.bound_l hc).2)
  refine ⟨Q,G,hq,fn0_of_function_l (ZF.modelsKP h) hg,?_⟩
  intro t A ha D
  obtain ⟨C,hc,hs⟩ := (sat t A).mp ((he t A).mp ha).2
  exact (hs D).trans ⟨fun e => e ▸ hc,fun hd => Transitions.value_unique hf hd hc⟩

/-- No choice is used to turn each club into a family or to witness width. -/
theorem weak_of_square (h : M.Models ZF) (hn : ∃ i, M.mem i κ)
    (hs : ShortSystem κ θ S F) : ∃ G, Families h κ θ S G := by
  obtain ⟨P,hp,hf,hr⟩ := hs
  obtain ⟨Q,G,hq,hg,hrow⟩ := singleton_rows h hf
  refine ⟨G,P,Q,hp,hq,hg,?_⟩
  intro t A ha
  obtain ⟨C,_,hc⟩ := hf.2.1 t (hg.bound_l ha).1
  refine ⟨⟨C,(hrow t A ha C).mpr hc⟩,?_,?_⟩
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨j,hj,_⟩ := ZF.exists_constantFunction h (kp_pair_l (ZF.modelsKP h)) (source := A) hi
    exact ⟨j,hj,fun x y _ hx hy => Transitions.value_unique hf
      ((hrow t A ha x).mp (hj.input_mem_of_pairMember hx))
      ((hrow t A ha y).mp (hj.input_mem_of_pairMember hy))⟩
  · intro D hd
    obtain ⟨cl,sh,co⟩ := hr t D ((hrow t A ha D).mp hd)
    refine ⟨cl,sh,?_⟩
    intro a hac
    obtain ⟨has,he⟩ := co a hac
    obtain ⟨B,_,hb⟩ := hg.2.1 a has
    obtain ⟨E,_,hE⟩ := hf.2.1 a has
    exact ⟨has,B,E,hb,(hrow a B hb E).mpr hE,he E hE⟩

def limits_m {n} (θ S : Term n) : Formula 1 n :=
  .forallE <| .iff (.mem .newest S.weaken) (acc_m θ.weaken θ.weaken .newest)
derive_free_closed limits_m

def admissible_m {n} (k S G t C : Term n) : Formula 1 n :=
  .conj (club_m C t) <| .conj (short_m k C) <|
    .forallE <| .imp (acc_m C.weaken t.weaken .newest) <|
      .conj (.mem .newest S.weaken) <| .existsE <| .existsE <|
        .conj (rd_entry0_m (.bound 2) (.bound 1) G.weaken.weaken.weaken) <|
        .conj (.mem .newest (.bound 1)) (trace_m C.weaken.weaken.weaken (.bound 2) .newest)
derive_free_closed admissible_m

def families_m {n} (k θ S G : Term n) : Formula 1 n :=
  .existsE <| .existsE <| .conj (Formula.isPowerSet (.bound 1) θ.weaken.weaken) <|
    .conj (Formula.isPowerSet .newest (.bound 1)) <|
    .conj (fn0_m S.weaken.weaken .newest G.weaken.weaken) <|
    .forallE <| .forallE <| .imp (rd_entry0_m (.bound 1) .newest G.weaken.weaken.weaken.weaken) <|
      .conj (Formula.existsMem .newest .truth) <|
      .conj (Formula.cardinalLessOrEqual kpair_convention_l .newest k.weaken.weaken.weaken.weaken) <|
      Formula.forallMem .newest <| admissible_m k.weaken.weaken.weaken.weaken.weaken
        S.weaken.weaken.weaken.weaken.weaken G.weaken.weaken.weaken.weaken.weaken (.bound 2) .newest
derive_free_closed families_m

theorem limits_sat {n} (ρ : Env M n) (θ S : Term n) :
    Formula.satisfies ρ (limits_m θ S) ↔ Limits (θ.eval ρ) (S.eval ρ) := by
  simp only [limits_m,Limits,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,acc_sat,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

theorem admissible_sat (he : Extensional M) {n} (ρ : Env M n) (k S G t C : Term n) :
    Formula.satisfies ρ (admissible_m k S G t C) ↔
      Admissible (k.eval ρ) (S.eval ρ) (G.eval ρ) (t.eval ρ) (C.eval ρ) := by
  simp only [admissible_m,Admissible,Formula.satisfies_conj_iff,club_sat,short_sat he,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,acc_sat,Formula.satisfies_mem_iff,
    Formula.satisfies_exists_iff,rd_entry0_sat_l he,trace_sat,Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  rfl

theorem families_sat (h : M.Models ZF) {n} (ρ : Env M n) (k θ S G : Term n) :
    Formula.satisfies ρ (families_m k θ S G) ↔
      Families h (k.eval ρ) (θ.eval ρ) (S.eval ρ) (G.eval ρ) := by
  simp only [families_m,Families,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_isPowerSet_iff,fn0_sat_l h.1,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,rd_entry0_sat_l h.1,Formula.satisfies_existsMem_iff,
    Formula.satisfies_truth_iff,and_true,Formula.satisfies_cardinalLessOrEqual_iff
      (kp_pair_l (ZF.modelsKP h)) h.1,Formula.satisfies_forallMem_iff,admissible_sat h.1,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

def square_m {n} (k θ : Term n) : Formula 1 n :=
  .existsE <| .conj (limits_m θ.weaken .newest) <|
    .existsE <| system_m k.weaken.weaken θ.weaken.weaken (.bound 1) .newest
derive_free_closed square_m

def weak_m {n} (k θ : Term n) : Formula 1 n :=
  .existsE <| .conj (limits_m θ.weaken .newest) <|
    .existsE <| families_m k.weaken.weaken θ.weaken.weaken (.bound 1) .newest
derive_free_closed weak_m

def implication_m : Formula 1 0 :=
  .forallE <| .forallE <| .forallE <|
    .imp (Formula.isOmega (.bound 2)) <|
    .imp (Formula.isInfiniteCardinal kpair_convention_l (.bound 2) (.bound 1)) <|
    .imp (hartogs_m kpair_convention_l .newest (.bound 1)) <|
    .imp (square_m (.bound 1) .newest) (weak_m (.bound 1) .newest)
derive_free_closed implication_m

def implication : Sentence := ⟨implication_m,implication_m_freeClosed⟩

theorem implication_models (h : M.Models ZF) : M.SatisfiesSentence implication := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  change Formula.satisfies _ implication_m
  simp only [implication_m,square_m,weak_m,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,Formula.satisfies_isOmega_iff,
    Formula.satisfies_isInfiniteCardinal_iff (kp_pair_l (ZF.modelsKP h)) h.1,
    Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,limits_sat,system_sat h.1,families_sat h]
  rintro ω κ θ hw hk _ ⟨S,hs,F,hf⟩
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨i,hi⟩ := hk.2
  obtain ⟨x,hx,_⟩ := hi.1.2.2 z hz
  exact ⟨S,hs,weak_of_square h ⟨x,hx⟩ hf⟩

theorem implication_derives : Derives ZF implication :=
  FiniteTruth.ProjectBridge.derives_of_models .extensionality fun _ => implication_models

theorem implication_in_L_derives : Derives ZF (inL implication) :=
  relativize _ fun _ => implication_models

/-- A single column of clubs, with an internal small cover for all
accumulation traces at each level. The column need not be coherent. -/
def Thin (h : M.Models ZF) (κ θ S F : M.Domain) : Prop :=
  (∃ P, M.IsPowerSetOf P θ ∧ Fn0_d S P F) ∧
  (∀ t C, Rd_entry_d t C F → ClubIn C t ∧ Short κ C) ∧
  ∀ a, M.mem a S → ∃ B, M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP h)) B κ ∧
    ∀ t C, Rd_entry_d t C F → Acc C t a → ∃ D, M.mem D B ∧ Trace C a D

theorem select_column (hz : M.Models ZFC)
    (hg : Families (ZFC.models_zf_l hz) κ θ S G) :
    ∃ F, Thin (ZFC.models_zf_l hz) κ θ S F := by
  let h := ZFC.models_zf_l hz
  obtain ⟨P,Q,hp,hq,hg,hr⟩ := hg
  let φ : BinarySchema 1 := {body := .existsE <| .conj (rd_entry0_m (.bound 2) .newest (.bound 3)) (.mem (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => G,fun _ => G⟩
  have sat (t C) : φ.denote ρ t C ↔ ∃ A, Rd_entry_d t A G ∧ M.mem C A := by
    simp only [φ,BinarySchema.denote,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l h.1,Formula.satisfies_mem_iff]
    rfl
  obtain ⟨F,hf,he⟩ := ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP h)) hz φ ρ
    (X := S) (Y := P) (by
      intro t ht
      obtain ⟨A,ha,ha'⟩ := hg.2.1 t ht
      obtain ⟨C,hc⟩ := (hr t A ha').1
      exact ⟨C,(hq A).mp ha C hc,(sat t C).mpr ⟨A,ha',hc⟩⟩)
  have good (t C) (hc : Rd_entry_d t C F) : Admissible κ S G t C := by
    obtain ⟨A,ha,hC⟩ := (sat t C).mp (he t C hc)
    exact (hr t A ha).2.2 C hC
  refine ⟨F,⟨P,hp,fn0_of_function_l (ZF.modelsKP h) hf⟩,
    fun t C hc => ⟨(good t C hc).1,(good t C hc).2.1⟩,?_⟩
  intro a ha
  obtain ⟨B,_,hb⟩ := hg.2.1 a ha
  refine ⟨B,(hr a B hb).2.1,?_⟩
  intro t C hc hac
  obtain ⟨A,D,hA,hd,ht⟩ := ((good t C hc).2.2 a hac).2
  obtain rfl := Transitions.value_unique hg hb hA
  exact ⟨D,hd,ht⟩

def thin_m {n} (k θ S F : Term n) : Formula 1 n :=
  .conj (.existsE <| .conj (Formula.isPowerSet .newest θ.weaken)
    (fn0_m S.weaken .newest F.weaken)) <|
  .conj (.forallE <| .forallE <| .imp (rd_entry0_m (.bound 1) .newest F.weaken.weaken)
    (.conj (club_m .newest (.bound 1)) (short_m k.weaken.weaken .newest))) <|
  Formula.forallMem S <| .existsE <|
    .conj (Formula.cardinalLessOrEqual kpair_convention_l .newest k.weaken.weaken) <|
    .forallE <| .forallE <| .imp (rd_entry0_m (.bound 1) .newest F.weaken.weaken.weaken.weaken) <|
      .imp (acc_m .newest (.bound 1) (.bound 3)) <|
        Formula.existsMem (.bound 2) (trace_m (.bound 1) (.bound 4) .newest)
derive_free_closed thin_m

theorem thin_sat (h : M.Models ZF) {n} (ρ : Env M n) (k θ S F : Term n) :
    Formula.satisfies ρ (thin_m k θ S F) ↔
      Thin h (k.eval ρ) (θ.eval ρ) (S.eval ρ) (F.eval ρ) := by
  simp only [thin_m,Thin,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_isPowerSet_iff,fn0_sat_l h.1,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,rd_entry0_sat_l h.1,Formula.satisfies_existsMem_iff,
    Formula.satisfies_cardinalLessOrEqual_iff (kp_pair_l (ZF.modelsKP h)) h.1,
    Formula.satisfies_forallMem_iff,club_sat,short_sat h.1,acc_sat,trace_sat,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

def selection_m : Formula 1 0 :=
  .forallE <| .forallE <| .imp (weak_m (.bound 1) .newest) <|
    .existsE <| .conj (limits_m (.bound 1) .newest) <|
      .existsE <| thin_m (.bound 3) (.bound 2) (.bound 1) .newest
derive_free_closed selection_m

def selection : Sentence := ⟨selection_m,selection_m_freeClosed⟩

theorem selection_models (hz : M.Models ZFC) : M.SatisfiesSentence selection := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  change Formula.satisfies _ selection_m
  simp only [selection_m,weak_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,limits_sat,
    families_sat (ZFC.models_zf_l hz),thin_sat (ZFC.models_zf_l hz)]
  rintro κ θ ⟨S,hs,G,hg⟩
  exact ⟨S,hs,select_column hz hg⟩

theorem selection_in_L_derives : Derives ZF (inL selection) := by
  apply FiniteTruth.ProjectBridge.derives_of_models .extensionality
  intro M hz
  let hM := ZF.models_kpi_l hz
  let N := l_model_l hM
  let f := fun _ : FreeVarId => Classical.choice N.nonempty
  have hL := l_model_zfl_l hz
  have hZ : N.Models ZF := ⟨hL.1,fun s hs => hL.2 s (.zf hs)⟩
  have h := (Structure.satisfiesSentence_iff N selection).mp
    (selection_models (js_zfc_l hZ (hL.2 _ .constructible))) f
  have tr := (l_rel_sat_l hM selection_m ⟨Fin.elim0,f⟩).mp h
  rw [Structure.satisfiesSentence_iff]
  intro g
  exact (Formula.closed_env_l (l_rel_m selection_m) (l_rel_closed_l _ selection_m_freeClosed)
    (funext fun i => Fin.elim0 i)).mp tr

end InfinitaryCombinatorics.Jensen.Width
