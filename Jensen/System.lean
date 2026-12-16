import Thinning

/-! Uniform thinning over an internal index set. The input consists of
two graphs, for preliminary clubs and their containment relations. The
output is one internal function into the power set of the ambient ordinal. -/
noncomputable section
namespace InfinitaryCombinatorics.Jensen.System
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open Thinning
universe u
variable {M : Structure.{u}} {κ θ S A H t B R C F : M.Domain}

def Acc (B t a : M.Domain) : Prop := M.mem a t ∧ (∃ z, M.mem z a) ∧ CofinalIn B a

def Aligned (κ S A H t B R : M.Domain) : Prop :=
  ∀ a, Acc B t a → M.mem a S ∧ ∀ E K, Rd_entry_d a E A → Rd_entry_d a K H →
    Trace B a E ∧ Compatible κ B R a K

def Prepared (κ θ S A H : M.Domain) : Prop :=
  M.IsOrdinal θ ∧ M.MemberSubset S θ ∧ ∃ P Q, Fn0_d S P A ∧ Fn0_d S Q H ∧
    ∀ t, M.mem t S → ∀ B R, Rd_entry_d t B A → Rd_entry_d t R H →
      Thinning.Row κ t B R ∧ Aligned κ S A H t B R

def ShortSystem (κ θ S F : M.Domain) : Prop :=
  ∃ P, M.IsPowerSetOf P θ ∧ Fn0_d S P F ∧
    ∀ t C, Rd_entry_d t C F → ClubIn C t ∧ Short κ C ∧
      ∀ a, Acc C t a → M.mem a S ∧ ∀ D, Rd_entry_d a D F → Trace C a D

def AtRow (κ A H t C : M.Domain) : Prop :=
  ∃ B R, Rd_entry_d t B A ∧ Rd_entry_d t R H ∧
    ∀ x, M.mem x C ↔ M.mem x B ∧ Record κ B R x

def atRow_m {n} (k A H t C : Term n) : Formula 1 n :=
  .existsE <| .existsE <|
    .conj (rd_entry0_m t.weaken.weaken (.bound 1) A.weaken.weaken) <|
    .conj (rd_entry0_m t.weaken.weaken .newest H.weaken.weaken) <|
    .forallE <| .iff (.mem .newest C.weaken.weaken.weaken)
      (.conj (.mem .newest (.bound 2))
        (record_m k.weaken.weaken.weaken (.bound 2) (.bound 1) .newest))
derive_free_closed atRow_m

theorem atRow_sat (he : Extensional M) {n} (ρ : Env M n) (k A H t C : Term n) :
    Formula.satisfies ρ (atRow_m k A H t C) ↔
    AtRow (k.eval ρ) (A.eval ρ) (H.eval ρ) (t.eval ρ) (C.eval ρ) := by
  simp only [atRow_m,AtRow,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
    rd_entry0_sat_l he,record_sat he,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

theorem unique {P Q D : M.Domain} (he : Extensional M)
    (ha : Fn0_d S P A) (hh : Fn0_d S Q H) (hc : AtRow κ A H t C)
    (hd : AtRow κ A H t D) : C = D := by
  obtain ⟨B,R,hb,hr,hc⟩ := hc
  obtain ⟨E,K,he',hk,hd⟩ := hd
  obtain rfl := ha.2.2 t (ha.bound_l hb).1 B (ha.bound_l hb).2 E (ha.bound_l he').2 hb he'
  obtain rfl := hh.2.2 t (hh.bound_l hr).1 R (hh.bound_l hr).2 K (hh.bound_l hk).2 hr hk
  exact he.eq_of_same_members _ _ fun x => (hc x).trans (hd x).symm

theorem assemble (h : M.Models ZF) (hp : Prepared κ θ S A H) :
    ∃ F, ShortSystem κ θ S F ∧ ∀ t C, Rd_entry_d t C F → AtRow κ A H t C := by
  obtain ⟨ho,hs,P,Q,ha,hh,hr⟩ := hp
  obtain ⟨W,hw⟩ := ZF.exists_powerSet h θ
  let φ : BinarySchema 3 := {code := closedₛ atRow_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases A (fun _ => H)),fun _ => κ⟩
  have sat (t C) : φ.denote ρ t C ↔ AtRow κ A H t C := by
    simp only [φ,BinarySchema.read_open,atRow_sat h.1]
    rfl
  obtain ⟨F,hf,hg⟩ := ZF.exists_setFunctionFromTo_of_denote h (kp_pair_l (ZF.modelsKP h))
    φ ρ (source := S) (target := W)
    (by
      intro t ht
      obtain ⟨B,_,hb⟩ := ha.2.1 _ ht
      obtain ⟨R,_,hr⟩ := hh.2.1 _ ht
      obtain ⟨C,hc⟩ := records h κ B R
      exact ⟨C,(sat t C).mpr ⟨B,R,hb,hr,hc⟩⟩)
    (fun _ _ _ _ hx hy => unique h.1 ha hh ((sat _ _).mp hx) ((sat _ _).mp hy))
    (by
      intro t C ht hc
      obtain ⟨B,R,hb,hR,hc⟩ := (sat t C).mp hc
      have r := (hr t ht B R hb hR).1
      exact (hw C).mpr fun x hx => ho.transitive t (hs _ ht) x (r.closed.1 x ((hc x).mp hx).1))
  have get (t C) (he : Rd_entry_d t C F) := (sat t C).mp ((hg t C).mp he).2
  refine ⟨F,⟨W,hw,fn0_of_function_l (ZF.modelsKP h) hf,?_⟩,get⟩
  intro t C ht
  obtain ⟨B,R,hb,hR,hc⟩ := get _ _ ht
  obtain ⟨r,hal⟩ := hr t ((hg t C).mp ht).1 B R hb hR
  have hc' := record_closed h r hc
  refine ⟨hc',record_short h r hc,?_⟩
  rintro a ⟨hat,hne,hco⟩
  have hac := hc'.2.2 a hat hne hco
  have hab : Acc B t a := by
    refine ⟨hat,hne,fun y hy => ?_⟩
    obtain ⟨z,hz,hz',hyz⟩ := hco y hy
    exact ⟨z,hz,((hc z).mp hz').1,hyz⟩
  obtain ⟨has,hal'⟩ := hal a hab
  refine ⟨has,fun D hd => ?_⟩
  obtain ⟨E,K,he,hk,hd'⟩ := get a D hd
  obtain ⟨he',hk'⟩ := hal' _ _ he hk
  exact records_trace h r hc hd' hac he' hk'


def trace_m {n} (B a E : Term n) : Formula 1 n :=
  .forallE <| .iff (.mem .newest E.weaken)
    (.conj (.mem .newest B.weaken) (.mem .newest a.weaken))
derive_free_closed trace_m

def acc_m {n} (B t a : Term n) : Formula 1 n :=
  .conj (.mem a t) (.conj (Formula.existsMem a .truth) (cofinal_m B a))
derive_free_closed acc_m

def compatible_m {n} (k B R a K : Term n) : Formula 1 n :=
  Formula.forallMem B <| .imp (.mem .newest a.weaken) <| Formula.forallMem k.weaken <|
    .conj (.imp (rd_entry0_m (.bound 1) .newest R.weaken.weaken)
      (rd_entry0_m (.bound 1) .newest K.weaken.weaken)) <|
    .imp (rd_entry0_m a.weaken.weaken .newest R.weaken.weaken) <|
    .imp (rd_entry0_m (.bound 1) .newest K.weaken.weaken)
      (rd_entry0_m (.bound 1) .newest R.weaken.weaken)
derive_free_closed compatible_m

def aligned_m {n} (k S A H t B R : Term n) : Formula 1 n :=
  .forallE <| .imp (acc_m B.weaken t.weaken .newest) <|
  .conj (.mem .newest S.weaken) <| .forallE <| .forallE <|
    .imp (rd_entry0_m (.bound 2) (.bound 1) A.weaken.weaken.weaken) <|
    .imp (rd_entry0_m (.bound 2) .newest H.weaken.weaken.weaken) <|
    .conj (trace_m B.weaken.weaken.weaken (.bound 2) (.bound 1))
      (compatible_m k.weaken.weaken.weaken B.weaken.weaken.weaken R.weaken.weaken.weaken
        (.bound 2) .newest)
derive_free_closed aligned_m

theorem acc_sat {n} (ρ : Env M n) (B t a : Term n) :
    Formula.satisfies ρ (acc_m B t a) ↔ Acc (B.eval ρ) (t.eval ρ) (a.eval ρ) := by
  simp only [acc_m,Acc,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_existsMem_iff,Formula.satisfies_truth_iff,and_true,cofinal_sat]

theorem trace_sat {n} (ρ : Env M n) (B a E : Term n) :
    Formula.satisfies ρ (trace_m B a E) ↔ Trace (B.eval ρ) (a.eval ρ) (E.eval ρ) := by
  simp only [trace_m,Trace,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]

theorem compatible_sat (he : Extensional M) {n} (ρ : Env M n) (k B R a K : Term n) :
    Formula.satisfies ρ (compatible_m k B R a K) ↔
      Compatible (k.eval ρ) (B.eval ρ) (R.eval ρ) (a.eval ρ) (K.eval ρ) := by
  simp only [compatible_m,Compatible,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l he,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

theorem aligned_sat (he : Extensional M) {n} (ρ : Env M n) (k S A H t B R : Term n) :
    Formula.satisfies ρ (aligned_m k S A H t B R) ↔
      Aligned (k.eval ρ) (S.eval ρ) (A.eval ρ) (H.eval ρ) (t.eval ρ) (B.eval ρ) (R.eval ρ) := by
  simp only [aligned_m,Aligned,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l he,trace_sat,acc_sat,
    compatible_sat he,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

def prepared_m {n} (k θ S A H : Term n) : Formula 1 n :=
  .conj (Formula.isOrdinal θ) <| .conj (Formula.subset S θ) <| .existsE <| .existsE <|
    .conj (fn0_m S.weaken.weaken (.bound 1) A.weaken.weaken) <|
    .conj (fn0_m S.weaken.weaken .newest H.weaken.weaken) <|
    Formula.forallMem S.weaken.weaken <| .forallE <| .forallE <|
      .imp (rd_entry0_m (.bound 2) (.bound 1) A.weaken.weaken.weaken.weaken.weaken) <|
      .imp (rd_entry0_m (.bound 2) .newest H.weaken.weaken.weaken.weaken.weaken) <|
      .conj (Thinning.row_m k.weaken.weaken.weaken.weaken.weaken (.bound 2) (.bound 1) .newest)
        (aligned_m k.weaken.weaken.weaken.weaken.weaken S.weaken.weaken.weaken.weaken.weaken
          A.weaken.weaken.weaken.weaken.weaken H.weaken.weaken.weaken.weaken.weaken
          (.bound 2) (.bound 1) .newest)
derive_free_closed prepared_m

def system_m {n} (k θ S F : Term n) : Formula 1 n :=
  .existsE <| .conj (Formula.isPowerSet .newest θ.weaken) <|
    .conj (fn0_m S.weaken .newest F.weaken) <| .forallE <| .forallE <|
    .imp (rd_entry0_m (.bound 1) .newest F.weaken.weaken.weaken) <|
    .conj (club_m .newest (.bound 1)) <| .conj (short_m k.weaken.weaken.weaken .newest) <|
    .forallE <| .imp (acc_m (.bound 1) (.bound 2) .newest) <|
    .conj (.mem .newest S.weaken.weaken.weaken.weaken) <| .forallE <|
      .imp (rd_entry0_m (.bound 1) .newest F.weaken.weaken.weaken.weaken.weaken)
        (trace_m (.bound 2) (.bound 1) .newest)
derive_free_closed system_m

theorem prepared_sat (he : Extensional M) {n} (ρ : Env M n) (k θ S A H : Term n) :
    Formula.satisfies ρ (prepared_m k θ S A H) ↔
      Prepared (k.eval ρ) (θ.eval ρ) (S.eval ρ) (A.eval ρ) (H.eval ρ) := by
  simp only [prepared_m,Prepared,Formula.satisfies_isOrdinal_iff,Formula.satisfies_subset_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_exists_iff,Formula.satisfies_forallMem_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,fn0_sat_l he,rd_entry0_sat_l he,
    Thinning.row_sat he,aligned_sat he,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

theorem system_sat (he : Extensional M) {n} (ρ : Env M n) (k θ S F : Term n) :
    Formula.satisfies ρ (system_m k θ S F) ↔
      ShortSystem (k.eval ρ) (θ.eval ρ) (S.eval ρ) (F.eval ρ) := by
  simp only [system_m,ShortSystem,Formula.satisfies_isPowerSet_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_mem_iff,fn0_sat_l he,rd_entry0_sat_l he,short_sat he,club_sat,acc_sat,
    trace_sat,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

def assembly_m : Formula 1 0 :=
  .forallE <| .forallE <| .forallE <| .forallE <| .forallE <|
    .imp (prepared_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) <|
    .existsE <| system_m (.bound 5) (.bound 4) (.bound 3) .newest
derive_free_closed assembly_m

def assemblySentence : Sentence := ⟨assembly_m,assembly_m_freeClosed⟩

theorem assembly_models (h : M.Models ZF) : M.SatisfiesSentence assemblySentence := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  change Formula.satisfies _ assembly_m
  simp only [assembly_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    prepared_sat h.1,Formula.satisfies_exists_iff,system_sat h.1]
  intro κ θ S A H hp
  obtain ⟨F,hf,_⟩ := assemble h hp
  exact ⟨F,hf⟩

theorem assembly_derives : Derives ZF assemblySentence :=
  of_models .extensionality fun _ => assembly_models

theorem assembly_in_L_derives : Derives ZF (inL assemblySentence) :=
  relativize _ fun _ => assembly_models

/-! The range argument for Σ₁ queries. The schema family is external.
Here we only transfer queries whose three parameters have matching
collapse entries. Higher fine-structural reducts require separate maps. -/

variable {X U V p q a K : M.Domain}

def Generated (Γ : Delta0UnarySchema 3 → Prop) (U p i y : M.Domain) : Prop :=
  M.mem y U ∧ ∃ φ, Γ φ ∧ ∃ w, M.mem w U ∧
    φ.toUnarySchema.denote
      (⟨Fin.cases y (Fin.cases i (fun _ => p)),fun _ => p⟩ : Env M 3) w

theorem generated_iff (Γ : Delta0UnarySchema 3 → Prop)
    (s : S1_sub_d X U) (hf : Mc_iso_d X V F) (hu : M.TransitiveSet U)
    (hv : M.TransitiveSet V) (hp : Rd_entry_d p q F)
    {i j y z : M.Domain} (hi : Rd_entry_d i j F) (hy : Rd_entry_d y z F) :
    Generated Γ U p i y ↔ Generated Γ V q j z := by
  let ρ : Env (rt_model_l X s.nonempty) 3 :=
    ⟨Fin.cases ⟨y,(hf.function.bound_l hy).1⟩
      (Fin.cases ⟨i,(hf.function.bound_l hi).1⟩ (fun _ => ⟨p,(hf.function.bound_l hp).1⟩)),
      fun _ => ⟨p,(hf.function.bound_l hp).1⟩⟩
  let η : Env (rt_model_l U s.target_nonempty_l) 3 :=
    ⟨fun k => ⟨(ρ.bound k).val,s.subset _ (ρ.bound k).property⟩,
      fun k => ⟨(ρ.free k).val,s.subset _ (ρ.free k).property⟩⟩
  let ζ : Env (rt_model_l V (hf.nonempty_l s.nonempty)) 3 :=
    ⟨Fin.cases ⟨z,(hf.function.bound_l hy).2⟩
      (Fin.cases ⟨j,(hf.function.bound_l hi).2⟩ (fun _ => ⟨q,(hf.function.bound_l hp).2⟩)),
      fun _ => ⟨q,(hf.function.bound_l hp).2⟩⟩
  have he : ∀ k, Rd_entry_d (ρ.bound k).val (ζ.bound k).val F :=
    Fin.cases hy (Fin.cases hi (fun _ => hp))
  have tr (φ : Delta0UnarySchema 3) :
      (∃ w, φ.toUnarySchema.denote η w) ↔ ∃ w, φ.toUnarySchema.denote ζ w := by
    have hm := hf.formula_l _ _ (.existsE φ.code.erase)
      (by simpa only [Definitional.Formula.FreeClosed] using (Definitional.ClosedFormula.closed φ.code)) ρ ζ he
    exact (s.witness _ _ φ ρ η (fun _ => rfl)).symm.trans
      (by
        simp only [UnarySchema.denote_iff]
        exact (Formula.satisfies_exists_iff ρ φ.code.erase).symm.trans
          (hm.trans (Formula.satisfies_exists_iff ζ φ.code.erase)))
  have up (φ : Delta0UnarySchema 3) (w : (rt_model_l U s.target_nonempty_l).Domain) :
      φ.toUnarySchema.denote η w ↔ φ.toUnarySchema.denote
        (⟨Fin.cases y (Fin.cases i (fun _ => p)),fun _ => p⟩ : Env M 3) w.val := by
    simp only [UnarySchema.denote_iff]
    exact (rt_model_delta_l hu _ φ.delta0 (η.push w)).trans
      (Formula.closed_env_l _ (Definitional.ClosedFormula.closed φ.code) (funext
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))
  have down (φ : Delta0UnarySchema 3) (w : (rt_model_l V (hf.nonempty_l s.nonempty)).Domain) :
      φ.toUnarySchema.denote ζ w ↔ φ.toUnarySchema.denote
        (⟨Fin.cases z (Fin.cases j (fun _ => q)),fun _ => q⟩ : Env M 3) w.val := by
    simp only [UnarySchema.denote_iff]
    exact (rt_model_delta_l hv _ φ.delta0 (ζ.push w)).trans
      (Formula.closed_env_l _ (Definitional.ClosedFormula.closed φ.code) (funext
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))
  constructor
  · rintro ⟨_,φ,hφ,w,hw,hw'⟩
    obtain ⟨v,hv'⟩ := (tr φ).mp ⟨⟨w,hw⟩,
      (up φ ⟨w,hw⟩).mpr hw'⟩
    exact ⟨(hf.function.bound_l hy).2,φ,hφ,v.val,v.property,
      (down φ v).mp hv'⟩
  · rintro ⟨_,φ,hφ,w,hw,hw'⟩
    obtain ⟨v,hv'⟩ := (tr φ).mpr ⟨⟨w,hw⟩,
      (down φ ⟨w,hw⟩).mpr hw'⟩
    exact ⟨s.subset _ (hf.function.bound_l hy).1,φ,hφ,v.val,v.property,
      (up φ v).mp hv'⟩

/-- Express the earlier range below a cut by its direct image under
the collapse at the cut. Only the reverse direction needs containment
of the whole upper family in the cut. -/
theorem compatible_of_queries (Γ : Delta0UnarySchema 3 → Prop)
    (s : S1_sub_d X U) (hf : Mc_iso_d X V F) (hu : M.TransitiveSet U)
    (hv : M.TransitiveSet V) (hp : Rd_entry_d p q F)
    (fix : ∀ i, M.mem i κ → Rd_entry_d i i F)
    (cut : ∀ i, M.mem i κ → Rd_entry_d a i R → ∀ z, Generated Γ U p i z → M.mem z X)
    (ranges : ∀ y, M.mem y B → M.mem y a → ∃ Y,
      ∀ i, M.mem i κ →
      (Rd_entry_d y i R ↔ ∀ z, Generated Γ U p i z → M.mem z Y) ∧
      (Rd_entry_d y i K ↔ ∀ w, Generated Γ V q i w → ∃ z, M.mem z Y ∧ Rd_entry_d z w F)) :
    Compatible κ B R a K := by
  intro y hy hya i hi
  obtain ⟨Y,hY⟩ := ranges y hy hya
  obtain ⟨hr,hk⟩ := hY i hi
  constructor
  · intro h
    apply hk.mpr
    intro w hw
    obtain ⟨z,hz⟩ := hf.onto w hw.1
    exact ⟨z,hr.mp h z ((generated_iff Γ s hf hu hv hp (fix i hi) hz).mpr hw),hz⟩
  · intro ha h
    apply hr.mpr
    intro z hz
    obtain ⟨w,_,hw⟩ := hf.function.2.1 z (cut i hi ha z hz)
    obtain ⟨v,hv',he⟩ := hk.mp h w ((generated_iff Γ s hf hu hv hp (fix i hi) hw).mp hz)
    exact (hf.injective _ _ _ he hw) ▸ hv'

end InfinitaryCombinatorics.Jensen.System
