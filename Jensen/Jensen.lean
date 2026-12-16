import YesMetaZFC.SetTheory.InnerModel.GCH.Model
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

/-! Simultaneous condensation of two subsets, intended for a guess
target and a club. All size comparisons are internal injections.
Uses the hull argument of YesMetaZFC InnerModel/GCH/Bounds. -/
noncomputable section
namespace InfinitaryCombinatorics.Jensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

/-- Completeness needs a derivation of extensionality. Both ZF and ZFL
include it as a theory sentence, independently of the model argument. -/
theorem of_models {T : Definitional.Project.Theory} {s : Sentence} (ext : T Axioms.extensionality)
    (h : SemanticallyEntails.{0} T s) : Derives T s := by
  apply FirstOrderSemantics.complete_l _ h
  have proof := Logic.FirstOrder.Derives.theory_axiom
    (free := []) (Γ := []) (T := fo_theory T)
    (show fo_theory T (fo_sentence Axioms.extensionality) from ⟨_, ext, rfl⟩)
  simpa [Logic.FirstOrder.Formula.fromSentence, Logic.FirstOrder.Renaming.emptyFree] using! proof

theorem pair_condensation (hZFC : M.Models ZFC) {ω κ θ x c : M.Domain}
    (hω : M.IsOmega ω)
    (hκ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ)
    (hθ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) θ κ)
    (hx : L_d x) (hc : L_d c) (hxκ : M.MemberSubset x κ) (hcκ : M.MemberSubset c κ) :
    ∃ b B, M.mem b θ ∧ J_d b B ∧ M.mem x B ∧ M.mem c B ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) B κ := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let hM := ZF.models_kpi_l hZF
  let I := kp_pair_l hKP
  obtain ⟨a, U, ha, hU⟩ := l_finite_bound_l hM (n := 3)
    (Fin.cases κ (Fin.cases x (fun _ => c)))
    (Fin.cases (l_ordinal_l hM hκ.1.1) (Fin.cases hx (fun _ => hc)))
  obtain ⟨D, hD⟩ := KP.exists_insert hKP κ x
  obtain ⟨A, hA⟩ := KP.exists_insert hKP D c
  have hDU : M.MemberSubset D U := fun z hz => ((hD z).mp hz).elim
    (jh_value_transitive_l hM ha.2 κ (hU 0) z) (fun he => he ▸ hU 1)
  have hAU : M.MemberSubset A U := fun z hz =>
    ((hA z).mp hz).elim (hDU z) (fun he => he ▸ hU 2)
  obtain ⟨G,hG⟩ := ZF.exists_identityBijection hZF I κ
  have hsize := ZF.infinite_insert_l I hZF hω hκ
    (ZF.infinite_insert_l I hZF hω hκ ⟨G,hG.1⟩ hD) hA
  obtain ⟨X,hs,hAX,hXκ⟩ := Internal.s1_hull_l I hZFC hω hκ ⟨x,hU 1⟩ hAU hsize
  obtain ⟨b,B,F,hb,hf,hbx,fixed⟩ := jc_bounded_condensation_l hM ha.1 ha.2 hs
  obtain ⟨H,hH⟩ := hbx
  obtain ⟨K,hK⟩ := hXκ
  have hbk := ZF.exists_compositionInjection hZF I hH hK
  have hκX : M.MemberSubset κ X := fun z hz =>
    hAX z ((hA z).mpr (Or.inl ((hD z).mpr (Or.inl hz))))
  have keep (z) (hz : M.mem z A) (hle : M.MemberSubset z κ) : M.mem z B :=
    (hf.function.bound_l (fixed κ hκ.1.1.transitive hκX z (hAX z hz) hle)).2
  exact ⟨b, B, (hθ.2 b hb.1).mpr hbk, hb,
    keep x ((hA x).mpr (Or.inl ((hD x).mpr (Or.inr rfl)))) hxκ,
    keep c ((hA c).mpr (Or.inr rfl)) hcκ,
    jh_cardinal_bound_l hZFC hω hκ hb.1 hbk hb.2⟩

def PairCapture (N : Structure.{u}) (h : N.Models ZFC) : Prop :=
  let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l h))
  ∀ {ω κ θ x c}, N.IsOmega ω → N.IsInfiniteCardinal I ω κ → N.IsHartogsNumber I θ κ →
    N.MemberSubset x κ → N.MemberSubset c κ →
    ∃ b B, N.mem b θ ∧ J_d b B ∧ N.mem x B ∧ N.mem c B ∧ N.CardinalLessOrEqual I B κ

theorem pair_capture_in_L (h : M.Models ZF) :
    PairCapture (l_model_l (ZF.models_kpi_l h)) (l_model_zfc_l h) := by
  intro ω κ θ x c hω hκ hθ hx hc
  have all := l_internal_constructible_l (ZF.models_kpi_l h)
  exact pair_condensation (l_model_zfc_l h) hω hκ hθ (all x) (all c) hx hc


/-! Pull actual witnesses out of an internal Σ₁ hull. In a nontransitive
hull a bounded matrix needs a separate upward absoluteness argument.
Query the same matrix with the witness as a parameter. -/

theorem hull_delta {X U : M.Domain} (s : S1_sub_d X U)
    {n} {φ : Formula 1 n} (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (ρ : Env (rt_model_l X s.nonempty) n)
    (η : Env (rt_model_l U s.target_nonempty_l) n)
    (he : ∀ i, (ρ.bound i).val = (η.bound i).val)
    (h : Formula.satisfies ρ φ) : Formula.satisfies η φ := by
  let ψ : Delta0UnarySchema n := {
    code := closedₛ[(Definitional.Formula.freeClosed_rename _ _).mpr hc] φ.rename Fin.succ
    delta0 := deltaₛ hd.rename_l _ }
  obtain ⟨z⟩ := s.nonempty
  have hx : ∃ y, ψ.toUnarySchema.denote ρ y := by
    simp only [ψ, UnarySchema.read_open]
    refine ⟨z, (Formula.satisfies_rename (ρ.push z) Fin.succ φ).mpr ?_⟩
    exact (Formula.closed_env_l _ hc (show ρ.bound =
      (Env.reindex (ρ.push z) Fin.succ).bound from funext fun _ => rfl)).mp h
  obtain ⟨w, hw⟩ := (s.witness _ _ ψ ρ η he).mp hx
  simp only [ψ, UnarySchema.read_open] at hw
  exact (Formula.closed_env_l _ hc (show (Env.reindex (η.push w) Fin.succ).bound =
    η.bound from funext fun _ => rfl)).mp ((Formula.satisfies_rename _ Fin.succ φ).mp hw)

/-- Select a witness in X whose bounded matrix holds in the ambient model. -/
theorem hull_pick {X U a b : M.Domain} (s : S1_sub_d X U) (hu : M.TransitiveSet U)
    (ha : M.mem a X) (hb : M.mem b X) (φ : Delta0UnarySchema 2) (R : M.Domain → Prop)
    (sat : ∀ ρ : Env M 3, ρ.bound 1 = a → ρ.bound 2 = b →
      (Formula.satisfies ρ φ.code.erase ↔ R (ρ.bound 0)))
    (h : ∃ y, M.mem y U ∧ R y) : ∃ y, M.mem y X ∧ R y := by
  let ρ : Env (rt_model_l X s.nonempty) 2 :=
    ⟨Fin.cases ⟨a, ha⟩ (fun _ => ⟨b, hb⟩), fun _ => ⟨a, ha⟩⟩
  let η : Env (rt_model_l U s.target_nonempty_l) 2 :=
    ⟨Fin.cases ⟨a, s.subset _ ha⟩ (fun _ => ⟨b, s.subset _ hb⟩), fun _ => ⟨a, s.subset _ ha⟩⟩
  have he : ∀ i, (ρ.bound i).val = (η.bound i).val := by
    intro i
    cases i using Fin.cases <;> rfl
  obtain ⟨y, hy, hr⟩ := h
  have hy' : ∃ w, φ.toUnarySchema.denote η w := by
    let w : (rt_model_l U s.target_nonempty_l).Domain := ⟨y, hy⟩
    refine ⟨w, (UnarySchema.denote_iff _ _ _).mpr ((rt_model_delta_l hu _ φ.delta0 (η.push w)).mpr ?_)⟩
    exact (sat _ rfl rfl).mpr hr
  obtain ⟨w, hw⟩ := (s.witness _ _ φ ρ η he).mpr hy'
  rw [UnarySchema.denote_iff] at hw
  let z : (rt_model_l U s.target_nonempty_l).Domain := ⟨w.val, s.subset _ w.property⟩
  have ht := hull_delta s φ.delta0 (Definitional.ClosedFormula.closed φ.code) (ρ.push w) (η.push z) (Fin.cases rfl he) hw
  exact ⟨w.val, w.property, (sat _ rfl rfl).mp ((rt_model_delta_l hu _ φ.delta0 _).mp ht)⟩

def inj_m {n} (A B F : Term n) : Formula 1 n :=
  .conj (fn0_m A B F)
    (Formula.forallMem A (Formula.forallMem A.weaken (Formula.forallMem B.weaken.weaken
      (.imp (rd_entry0_m (.bound 2) .newest F.weaken.weaken.weaken)
        (.imp (rd_entry0_m (.bound 1) .newest F.weaken.weaken.weaken)
          (Formula.extensionalEq (.bound 2) (.bound 1)))))))
derive_free_closed inj_m

def injectionQuery : Delta0UnarySchema 2 where
  code := closedₛ inj_m (.bound 1) (.bound 2) .newest
  delta0 := deltaₛ .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.atom _ _ _))))))

theorem injection_sat (hKP : M.Models KP) (ρ : Env M 3) :
    Formula.satisfies ρ injectionQuery.code.erase ↔
      M.IsSetInjectionFromTo (kp_pair_l hKP) (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) := by
  simp only [injectionQuery, Definitional.ClosedFormula.erase_of_open, inj_m, Formula.satisfies_conj_iff, fn0_sat_l hKP.1,
    Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, rd_entry0_sat_l hKP.1,
    Formula.satisfies_extensionalEq_iff_eq hKP.1, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  constructor
  · rintro ⟨hf, hi⟩
    exact ⟨fn0_function_l hKP hf, fun x y z hx hy =>
      hi x (hf.bound_l hx).1 y (hf.bound_l hy).1 z (hf.bound_l hx).2 hx hy⟩
  · intro hf
    exact ⟨fn0_of_function_l hKP hf.1, fun x _ y _ z _ => hf.2 x y z⟩


variable {X U B F ω κ δ : M.Domain}

theorem collapse_injections (hKP : M.Models KP) (s : S1_sub_d X U)
    (hu : M.TransitiveSet U) (hb : M.TransitiveSet B) (hf : Mc_iso_d X B F)
    (hk : Rd_entry_d κ δ F) (hw : Rd_entry_d ω ω F) :
    (∃ j, M.mem j U ∧ M.IsSetInjectionFromTo (kp_pair_l hKP) j κ ω) ↔
    (∃ j, M.mem j B ∧ M.IsSetInjectionFromTo (kp_pair_l hKP) j δ ω) := by
  let φ := injectionQuery
  let ρ : Env (rt_model_l X s.nonempty) 2 :=
    ⟨Fin.cases ⟨κ, (hf.function.bound_l hk).1⟩ (fun _ => ⟨ω, (hf.function.bound_l hw).1⟩),
      fun _ => ⟨κ, (hf.function.bound_l hk).1⟩⟩
  let η : Env (rt_model_l U s.target_nonempty_l) 2 :=
    ⟨fun i => ⟨(ρ.bound i).val, s.subset _ (ρ.bound i).property⟩,
      fun i => ⟨(ρ.free i).val, s.subset _ (ρ.free i).property⟩⟩
  let ζ : Env (rt_model_l B (hf.nonempty_l s.nonempty)) 2 :=
    ⟨Fin.cases ⟨δ, (hf.function.bound_l hk).2⟩ (fun _ => ⟨ω, (hf.function.bound_l hw).2⟩),
      fun _ => ⟨δ, (hf.function.bound_l hk).2⟩⟩
  have he : ∀ i, Rd_entry_d (ρ.bound i).val (ζ.bound i).val F := Fin.cases hk (fun _ => hw)
  have hm := hf.formula_l _ _ (.existsE φ.code.erase)
    (by simpa only [Definitional.Formula.FreeClosed] using (Definitional.ClosedFormula.closed φ.code)) ρ ζ he
  have ht : (∃ j, φ.toUnarySchema.denote η j) ↔ ∃ j, φ.toUnarySchema.denote ζ j :=
    (s.witness _ _ φ ρ η (fun _ => rfl)).symm.trans
      (by
        simp only [UnarySchema.denote_iff]
        exact (Formula.satisfies_exists_iff ρ φ.code.erase).symm.trans
          (hm.trans (Formula.satisfies_exists_iff ζ φ.code.erase)))
  simp only [UnarySchema.denote_iff] at ht
  constructor
  · rintro ⟨j, hj, hi⟩
    obtain ⟨w, hw⟩ := ht.mp ⟨⟨j, hj⟩,
      (rt_model_delta_l hu _ φ.delta0 (η.push ⟨j, hj⟩)).mpr ((injection_sat hKP _).mpr hi)⟩
    exact ⟨w.val, w.property, (injection_sat hKP _).mp
      ((rt_model_delta_l hb _ φ.delta0 (ζ.push w)).mp hw)⟩
  · rintro ⟨j, hj, hi⟩
    obtain ⟨w, hw⟩ := ht.mpr ⟨⟨j, hj⟩,
      (rt_model_delta_l hb _ φ.delta0 (ζ.push ⟨j, hj⟩)).mpr ((injection_sat hKP _).mpr hi)⟩
    exact ⟨w.val, w.property, (injection_sat hKP _).mp
      ((rt_model_delta_l hu _ φ.delta0 (η.push w)).mp hw)⟩

def inverseQuery : Delta0UnarySchema 2 where
  code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
  delta0 := deltaₛ rd_entry0_delta_l ..

/-- Every member of a countable ordinal in the hull is already in the
hull. The image of each member is an internal natural, even in a
nonstandard model. -/
theorem hull_downward (hKP : M.Models KP) (s : S1_sub_d X U)
    (hu : M.TransitiveSet U) (hw : M.mem ω X) (hwX : M.MemberSubset ω X)
    {α : M.Domain} (ha : M.mem α X)
    (h : ∃ j, M.mem j U ∧ M.IsSetInjectionFromTo (kp_pair_l hKP) j α ω) :
    M.MemberSubset α X := by
  obtain ⟨j, hj, hi⟩ := hull_pick s hu ha hw injectionQuery
    (fun j => M.IsSetInjectionFromTo (kp_pair_l hKP) j α ω)
    (fun ρ h₁ h₂ => by rw [injection_sat hKP, h₁, h₂]) h
  intro x hx
  obtain ⟨n, hn, he⟩ := hi.1.2.2 x hx
  have sat (ρ : Env M 3) (h₁ : ρ.bound 1 = n) (h₂ : ρ.bound 2 = j) :
      Formula.satisfies ρ inverseQuery.code.erase ↔ Rd_entry_d (ρ.bound 0) n j := by
    rw [← h₁, ← h₂]
    exact rd_entry0_sat_l hKP.1 ρ .newest (.bound 1) (.bound 2)
  obtain ⟨y, hy, hey⟩ := hull_pick s hu (hwX n hn) hj inverseQuery (fun y => Rd_entry_d y n j)
    sat ⟨x, hu α (s.subset _ ha) x hx, he⟩
  exact hi.2 y x n hey he ▸ hy

/-- The collapse takes every subset in the hull to its literal trace. -/
theorem collapse_trace (hM : M.Models KPi) (hb : ∃ b, J_d b B) (hf : Mc_iso_d X B F)
    (hδ : ∀ z, M.mem z δ ↔ M.mem z κ ∧ M.mem z X)
    (fix : ∀ z, M.mem z δ → Rd_entry_d z z F)
    {x y : M.Domain} (hx : M.MemberSubset x κ) (he : Rd_entry_d x y F) :
    ∀ z, M.mem z y ↔ M.mem z x ∧ M.mem z δ := by
  obtain ⟨b, hb⟩ := hb
  intro z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := hf.onto z
      (jh_value_transitive_l hM hb.2 y (hf.function.bound_l he).2 z hz)
    have hwx := (hf.member _ _ _ _ hw he).mpr hz
    have hwd := (hδ w).mpr ⟨hx _ hwx, (hf.function.bound_l hw).1⟩
    have eq : z = w := hf.function.2.2 w (hf.function.bound_l hw).1 z
      (hf.function.bound_l hw).2 w (hf.function.bound_l (fix w hwd)).2 hw (fix w hwd)
    exact eq.symm ▸ And.intro hwx hwd
  · rintro ⟨hz, hd⟩
    exact (hf.member _ _ _ _ (fix z hd) he).mp hz


/-- Strict unboundedness and closure at nonzero limit points. -/
def CofinalIn (c κ : M.Domain) : Prop :=
  ∀ α, M.mem α κ → ∃ z, M.mem z κ ∧ M.mem z c ∧ M.mem α z

def ClubIn (c κ : M.Domain) : Prop :=
  M.MemberSubset c κ ∧ CofinalIn c κ ∧
  ∀ δ, M.mem δ κ → (∃ z, M.mem z δ) → CofinalIn c δ → M.mem δ c

def AboveQuery : Delta0UnarySchema 2 where
  code := closedₛ .conj (.mem (.bound 1) .newest) (.mem .newest (.bound 2))
  delta0 := deltaₛ .conj (.mem ..) (.mem ..)

theorem hull_cofinal (s : S1_sub_d X U) (hu : M.TransitiveSet U)
    (hδ : ∀ z, M.mem z δ ↔ M.mem z κ ∧ M.mem z X)
    {c : M.Domain} (hc : M.mem c X) (hclub : ClubIn c κ) : CofinalIn c δ := by
  intro α ha
  obtain ⟨hak, haX⟩ := (hδ α).mp ha
  obtain ⟨z, _, hzc, haz⟩ := hclub.2.1 α hak
  obtain ⟨w, hw, haw, hwc⟩ := hull_pick s hu haX hc AboveQuery
    (fun w => M.mem α w ∧ M.mem w c) (by
      intro ρ h₁ h₂
      rw [← h₁, ← h₂]
      exact (Formula.satisfies_conj_iff _ _ _).trans
        (and_congr (Formula.satisfies_mem_iff ρ (.bound 1) .newest)
          (Formula.satisfies_mem_iff ρ .newest (.bound 2))))
    ⟨z, hu c (s.subset _ hc) z hzc, haz, hzc⟩
  exact ⟨w, (hδ w).mpr ⟨hclub.1 _ hwc, hw⟩, hwc, haw⟩

def Trace (x δ y : M.Domain) : Prop := ∀ z, M.mem z y ↔ M.mem z x ∧ M.mem z δ

/-- Candidate levels are defined independently of the target and the club.
The cutoff is failure to contain an injection from the stage into omega. -/
def Candidate (hZF : M.Models ZF) (ω δ y : M.Domain) : Prop :=
  M.MemberSubset y δ ∧ ∃ b B, J_d b B ∧ M.mem y B ∧
    ¬ ∃ j, M.mem j B ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) j δ ω

theorem capture_hull (hZFC : M.Models ZFC) (all : ∀ x : M.Domain, L_d x)
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ ω)
    {x : M.Domain} (hx : M.MemberSubset x κ) (p r : M.Domain) :
    ∃ δ y X V, M.mem δ κ ∧ M.mem ω δ ∧ Trace x δ y ∧ Candidate (ZFC.models_zf_l hZFC) ω δ y ∧
      S1_sub_d X V ∧ M.TransitiveSet V ∧ M.mem p X ∧ M.mem r X ∧ M.MemberSubset ω X ∧
      (∀ z, M.mem z δ ↔ M.mem z κ ∧ M.mem z X) ∧
      ∀ c, M.mem c X → M.MemberSubset c κ →
        ∃ z, Trace c δ z ∧ Candidate (ZFC.models_zf_l hZFC) ω δ z := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  let hM := ZF.models_kpi_l hZF
  obtain ⟨G, hG⟩ := ZF.exists_identityBijection hZF I ω
  have how := ZF.omega_cardinal_l I hZF hω
  have hωκ := (hκ.2 ω how.1).mpr ⟨G, hG.1⟩
  -- One set bounds all the injection witnesses required for downward closure.
  obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct hZF I κ ω
  obtain ⟨K, hK⟩ := ZF.exists_powerSet hZF P
  obtain ⟨a, V, ha, hV⟩ := l_finite_bound_l hM (n := 5)
    (Fin.cases κ (Fin.cases x (Fin.cases p (Fin.cases r (fun _ => K))))) (fun _ => all _)
  have hv := jh_value_transitive_l hM ha.2
  have hwV := hv κ (hV 0) ω hωκ
  obtain ⟨A, hA⟩ := KP.exists_insert hKP ω ω
  obtain ⟨D, hD⟩ := KP.exists_insert hKP A κ
  obtain ⟨E, hE⟩ := KP.exists_insert hKP D x
  obtain ⟨T, hT⟩ := KP.exists_insert hKP E p
  obtain ⟨W, hW⟩ := KP.exists_insert hKP T r
  have hav : M.MemberSubset A V := fun z hz =>
    ((hA z).mp hz).elim (hv ω hwV z) (fun e => e ▸ hwV)
  have hdv : M.MemberSubset D V := fun z hz =>
    ((hD z).mp hz).elim (hav z) (fun e => e ▸ hV 0)
  have hev : M.MemberSubset E V := fun z hz =>
    ((hE z).mp hz).elim (hdv z) (fun e => e ▸ hV 1)
  have htv : M.MemberSubset T V := fun z hz =>
    ((hT z).mp hz).elim (hev z) (fun e => e ▸ hV 2)
  have hwv : M.MemberSubset W V := fun z hz =>
    ((hW z).mp hz).elim (htv z) (fun e => e ▸ hV 3)
  have ht := ZF.countable_insert_l I hZF hω (ZF.countable_insert_l I hZF hω
    (ZF.countable_insert_l I hZF hω (ZF.countable_insert_l I hZF hω ⟨G, hG.1⟩ hA) hD) hE) hT
  obtain ⟨X, s, hwX, hsize⟩ := Internal.s1_hull_l I hZFC hω ⟨how, G, hG.1⟩
    ⟨κ, hV 0⟩ hwv (ZF.countable_insert_l I hZF hω ht hW)
  have htx : M.MemberSubset T X := fun z hz => hwX z ((hW z).mpr (.inl hz))
  have hex : M.MemberSubset E X := fun z hz => htx z ((hT z).mpr (.inl hz))
  have hdx : M.MemberSubset D X := fun z hz => hex z ((hE z).mpr (.inl hz))
  have hax : M.MemberSubset A X := fun z hz => hdx z ((hD z).mpr (.inl hz))
  have hwx : M.MemberSubset ω X := fun z hz => hax z ((hA z).mpr (.inl hz))
  have hw := hax ω ((hA ω).mpr (.inr rfl))
  have hk := hdx κ ((hD κ).mpr (.inr rfl))
  obtain ⟨δ, hd⟩ := KP.intersection_exists_d hKP κ X
  have hdX : M.MemberSubset δ X := fun z hz => ((hd z).mp hz).2
  have hdk : M.MemberSubset δ κ := fun z hz => ((hd z).mp hz).1
  have htr : M.TransitiveSet δ := by
    intro α hα β hβ
    have hακ := hdk α hα
    obtain ⟨j, hj⟩ := (hκ.2 α (hκ.1.mem hακ)).mp hακ
    have hjK : M.mem j K := by
      refine (hK j).mpr fun q hq => ?_
      obtain ⟨u, v, huv⟩ := hj.1.1.1 q hq
      have he : M.PairMember I u v j := ⟨q, huv, hq⟩
      exact (hP q).mpr ⟨u, hκ.1.transitive α hακ u (hj.1.input_mem_of_pairMember he),
        v, hj.1.output_mem_of_pairMember he, huv⟩
    exact (hd β).mpr ⟨hκ.1.transitive α hακ β hβ,
      hull_downward hKP s hv hw hwx (hdX α hα) ⟨j, hv K (hV 4) j hjK, hj⟩ β hβ⟩
  have hdo := KP.ordinal_of_transitive_l hKP htr (fun z hz => hκ.1.mem (hdk z hz))
  obtain ⟨R, hR⟩ := ZF.exists_inclusionInjection hZF I hdX
  obtain ⟨S, hS⟩ := hsize
  have hδκ := (hκ.2 δ hdo).mpr (ZF.exists_compositionInjection hZF I hR hS)
  have hωδ := (hd ω).mpr ⟨hωκ, hw⟩
  obtain ⟨b, B, F, hb, hf, _, fixed⟩ := jc_bounded_condensation_l hM ha.1 ha.2 s
  have fix (z) (hz : M.mem z δ) := fixed δ htr hdX z (hdX z hz) (htr z hz)
  obtain ⟨k, _, hke⟩ := hf.function.2.1 κ hk
  have eq : k = δ := by
    have ht := collapse_trace hM ⟨b, hb⟩ hf hd fix (x := κ) (fun _ h => h) hke
    exact hKP.1.eq_of_same_members k δ fun z =>
      (ht z).trans ⟨And.right, fun h => ⟨hdk z h, h⟩⟩
  subst k
  have hn := mt (collapse_injections hKP s hv (jh_value_transitive_l hM hb.2)
    hf hke (fix ω hωδ)).mpr (by
      rintro ⟨j, _, hj⟩
      exact hκ.not_cardinalLessOrEqual hKP ⟨j, hj⟩)
  have keep (t) (ht : M.mem t X) (htk : M.MemberSubset t κ) :
      ∃ y, Trace t δ y ∧ Candidate hZF ω δ y := by
    obtain ⟨y, hy, hey⟩ := hf.function.2.1 t ht
    have tr := collapse_trace hM ⟨b, hb⟩ hf hd fix htk hey
    exact ⟨y, tr, fun z hz => ((tr z).mp hz).2, b, B, hb, hy, hn⟩
  obtain ⟨y, hy, hcy⟩ := keep x (hex x ((hE x).mpr (.inr rfl))) hx
  exact ⟨δ, y, X, V, hδκ, hωδ, hy, hcy, s, hv, htx p ((hT p).mpr (.inr rfl)),
    hwX r ((hW r).mpr (.inr rfl)), hwx, hd, keep⟩

theorem capture (hZFC : M.Models ZFC) (all : ∀ x : M.Domain, L_d x)
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ ω)
    {x c : M.Domain} (hx : M.MemberSubset x κ) (hc : ClubIn c κ) :
    ∃ δ y z, M.mem δ κ ∧ M.mem ω δ ∧ M.mem δ c ∧ Trace x δ y ∧ Trace c δ z ∧
      Candidate (ZFC.models_zf_l hZFC) ω δ y ∧ Candidate (ZFC.models_zf_l hZFC) ω δ z := by
  obtain ⟨δ, y, X, V, hδκ, hωδ, hy, hcy, s, hv, hcX, _, _, hd, keep⟩ :=
    capture_hull hZFC all hω hκ hx c c
  obtain ⟨z, hz, hcz⟩ := keep c hcX hc.1
  have hδc := hc.2.2 δ hδκ ⟨ω, hωδ⟩ (hull_cofinal s hv hd hcX hc)
  exact ⟨δ, y, z, hδκ, hωδ, hδc, hy, hz, hcy, hcz⟩

/-- A level containing a countability witness for δ bounds every
candidate at δ. The numbering j is internal to the ambient model. -/
def Numbering (hZF : M.Models ZF) (ω δ j : M.Domain) : Prop :=
  let I := kp_pair_l (ZF.modelsKP hZF)
  ∃ b H, J_d b H ∧ M.IsSetInjectionFromTo I j H ω ∧
    ∃ i, M.mem i H ∧ M.IsSetInjectionFromTo I i δ ω

theorem numbered {hZF : M.Models ZF} {y j : M.Domain}
    (hc : Candidate hZF ω δ y) (hn : Numbering hZF ω δ j) :
    ∃ n, M.mem n ω ∧ Rd_entry_d y n j ∧ ∀ w, Rd_entry_d w n j → w = y := by
  let hKP := ZF.modelsKP hZF
  let hM := ZF.models_kpi_l hZF
  obtain ⟨_, b, B, hb, hy, hno⟩ := hc
  obtain ⟨a, H, ha, hj, i, hi, hinj⟩ := hn
  have hsub : M.MemberSubset b a := by
    rcases Structure.IsOrdinal.trichotomy hKP.1 hb.1 ha.1 (KP.difference_exists_d hKP)
      (KP.intersection_exists_d hKP b a) with he | h | h
    · exact fun z hz => (he z).mp hz
    · exact ha.1.transitive b h
    · exact (hno ⟨i, jh_value_transitive_l hM hb.2 H (jh_value_mem_l hM h ha.2 hb.2) i hi, hinj⟩).elim
  obtain ⟨n, hn, he⟩ := hj.1.2.2 y (jh_value_mono_l hM hsub hb.2 ha.2 y hy)
  exact ⟨n, hn, he, fun w hw => hj.2 w y n hw he⟩

theorem countable_level (hZFC : M.Models ZFC) (all : ∀ x : M.Domain, L_d x)
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ ω)
    (hδ : M.mem δ κ) :
    ∃ b H, M.mem b κ ∧ J_d b H ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) H ω ∧
      ∃ i, M.mem i H ∧ M.IsSetInjectionFromTo
        (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) i δ ω := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  let hM := ZF.models_kpi_l hZF
  have hd := hκ.1.mem hδ
  have hw := ZF.omega_cardinal_l I hZF hω
  obtain ⟨G, hG⟩ := ZF.exists_identityBijection hZF I ω
  have hwc : M.IsInfiniteCardinal I ω ω := ⟨hw, G, hG.1⟩
  have hsmall := (hκ.2 δ hd).mp hδ
  obtain ⟨i, hi⟩ := hsmall
  obtain ⟨a, V, ha, hv⟩ := l_finite_bound_l hM (n := 3)
    (Fin.cases δ (Fin.cases ω (fun _ => i))) (fun _ => all _)
  have tr := jh_value_transitive_l hM ha.2
  obtain ⟨A, hA⟩ := KP.exists_unionOfTwo hKP δ ω
  obtain ⟨D, hD⟩ := KP.exists_insert hKP A δ
  obtain ⟨T, hT⟩ := KP.exists_insert hKP D ω
  have hav : M.MemberSubset A V := fun z hz =>
    ((hA z).mp hz).elim (tr δ (hv 0) z) (tr ω (hv 1) z)
  have hdv : M.MemberSubset D V := fun z hz =>
    ((hD z).mp hz).elim (hav z) (fun e => e ▸ hv 0)
  have htv : M.MemberSubset T V := fun z hz =>
    ((hT z).mp hz).elim (hdv z) (fun e => e ▸ hv 1)
  have hsz := ZF.infinite_union_two_l I hZF hω hwc ⟨i, hi⟩ ⟨G, hG.1⟩ hA
  obtain ⟨X, s, htx, R, hR⟩ := Internal.s1_hull_l I hZFC hω hwc ⟨δ, hv 0⟩ htv
    (ZF.countable_insert_l I hZF hω (ZF.countable_insert_l I hZF hω hsz hD) hT)
  obtain ⟨b, H, F, hb, hf, ⟨S, hS⟩, fix⟩ := jc_bounded_condensation_l hM ha.1 ha.2 s
  have hdx : M.MemberSubset D X := fun z hz => htx z ((hT z).mpr (.inl hz))
  have hax : M.MemberSubset A X := fun z hz => hdx z ((hD z).mpr (.inl hz))
  have hde := fix δ hd.transitive (fun z hz => hax z ((hA z).mpr (.inl hz)))
    δ (hdx δ ((hD δ).mpr (.inr rfl))) (fun _ h => h)
  have hwe := fix ω hw.1.transitive (fun z hz => hax z ((hA z).mpr (.inr hz)))
    ω (htx ω ((hT ω).mpr (.inr rfl))) (fun _ h => h)
  have hbw := ZF.exists_compositionInjection hZF I hS hR
  exact ⟨b, H, (hκ.2 b hb.1).mpr hbw, hb, jh_cardinal_bound_l hZFC hω hwc hb.1 hbw hb.2,
    (collapse_injections hKP s tr (jh_value_transitive_l hM hb.2) hf hde hwe).mp ⟨i, hv 2, hi⟩⟩

def numberingSchema : BinarySchema 1 where
  code := closedₛ .existsE (.existsE (.conj
    (.conj (KP.ord0_m (.bound 1)) (jh_value_m (.bound 1) .newest))
    (.conj (Formula.isInjectionFromTo kpair_convention_l (.bound 2) .newest (.bound 4))
      (Formula.existsMem .newest
        (Formula.isInjectionFromTo kpair_convention_l .newest (.bound 4) (.bound 5))))))

theorem numberings (hZFC : M.Models ZFC) (all : ∀ x : M.Domain, L_d x)
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ ω) :
    ∃ G, ∀ δ, M.mem δ κ → ∃ j, Rd_entry_d δ j G ∧ Numbering (ZFC.models_zf_l hZFC) ω δ j ∧
      ∀ j', Rd_entry_d δ j' G → j' = j := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  let hM := ZF.models_kpi_l hZF
  obtain ⟨V, hv⟩ := jh_value_exists_l hM κ
  obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct hZF I V ω
  obtain ⟨K, hK⟩ := ZF.exists_powerSet hZF P
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have sat δ j : numberingSchema.denote ρ δ j ↔ Numbering hZF ω δ j := by
    simp only [BinarySchema.read_open, numberingSchema, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, KP.ord0_sat_l hKP, jh_value_sat_l,
      Formula.satisfies_isInjectionFromTo_iff I hZF.1, Formula.satisfies_existsMem_iff]
    rfl
  obtain ⟨G, hg, hspec⟩ := ZFC.uniformize_formula_l I hZFC numberingSchema ρ (X := κ) (Y := K) (by
    intro δ hδ
    obtain ⟨b, H, hb, hh, ⟨j, hj⟩, hi⟩ := countable_level hZFC all hω hκ hδ
    refine ⟨j, (hK j).mpr ?_, (sat δ j).mpr ⟨b, H, hh, hj, hi⟩⟩
    intro q hq
    obtain ⟨x, n, he⟩ := hj.1.1.1 q hq
    have hx : M.PairMember I x n j := ⟨q, he, hq⟩
    exact (hP q).mpr ⟨x, jh_value_transitive_l hM hv H (jh_value_mem_l hM hb hh.2 hv) x
      (hj.1.input_mem_of_pairMember hx), n, hj.1.output_mem_of_pairMember hx, he⟩)
  refine ⟨G, fun δ hδ => ?_⟩
  obtain ⟨j, _, hj⟩ := hg.2.2 δ hδ
  exact ⟨j, hj, (sat δ j).mp (hspec δ j hj), fun j' he => hg.1.2 δ j' j he hj⟩


/-! Countably many columns. E codes pairs of an ordinal and a column
index. G selects a numbering at each stage. -/

def Bit (E G n δ β : M.Domain) : Prop :=
  ∃ j y q γ, Rd_entry_d δ j G ∧ Rd_entry_d y n j ∧ KPair_d M q β n ∧
    Rd_entry_d q γ E ∧ M.mem γ y

def bit_m {d} (E G n δ β : Term d) : Formula 1 d :=
  .existsE (.existsE (.existsE (.existsE
    (.conj (rd_entry0_m δ.weaken.weaken.weaken.weaken (.bound 3) G.weaken.weaken.weaken.weaken)
    (.conj (rd_entry0_m (.bound 2) n.weaken.weaken.weaken.weaken (.bound 3))
    (.conj (kpair0_m (.bound 1) β.weaken.weaken.weaken.weaken n.weaken.weaken.weaken.weaken)
    (.conj (rd_entry0_m (.bound 1) .newest E.weaken.weaken.weaken.weaken)
      (.mem .newest (.bound 2)))))))))
derive_free_closed bit_m

theorem bit_sat (he : Extensional M) {d} (ρ : Env M d) (E G n δ β : Term d) :
    Formula.satisfies ρ (bit_m E G n δ β) ↔
      Bit (E.eval ρ) (G.eval ρ) (n.eval ρ) (δ.eval ρ) (β.eval ρ) := by
  simp only [bit_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    rd_entry0_sat_l he, kpair0_sat_l he, Formula.satisfies_mem_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

def cofinal_m {d} (c k : Term d) : Formula 1 d :=
  Formula.forallMem k (Formula.existsMem k.weaken
    (.conj (.mem .newest c.weaken.weaken) (.mem (.bound 1) .newest)))
derive_free_closed cofinal_m

theorem cofinal_sat {d} (ρ : Env M d) (c k : Term d) :
    Formula.satisfies ρ (cofinal_m c k) ↔ CofinalIn (c.eval ρ) (k.eval ρ) := by
  simp only [cofinal_m, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

def club_m {d} (c k : Term d) : Formula 1 d :=
  .conj (Formula.subset c k) (.conj (cofinal_m c k) (Formula.forallMem k
    (.imp (Formula.existsMem .newest .truth)
      (.imp (cofinal_m c.weaken .newest) (.mem .newest c.weaken)))))
derive_free_closed club_m

theorem club_sat {d} (ρ : Env M d) (c k : Term d) :
    Formula.satisfies ρ (club_m c k) ↔ ClubIn (c.eval ρ) (k.eval ρ) := by
  simp only [club_m, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff,
    cofinal_sat, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_existsMem_iff, Formula.satisfies_truth_iff, and_true,
    Formula.satisfies_mem_iff, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

def Guesses (E G n x c : M.Domain) : Prop :=
  ∃ δ, M.mem δ c ∧ ∀ β, M.mem β δ → (M.mem β x ↔ Bit E G n δ β)

def badSchema : BinarySchema 3 where
  -- Parameters E,G,κ. The output p is the pair of a target x and a club c.
  code := closedₛ .existsE (.existsE (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
    (.conj (Formula.subset (.bound 1) (.bound 6))
    (.conj (club_m .newest (.bound 6))
      (.neg (Formula.existsMem .newest (Formula.forallMem .newest
        (.iff (.mem .newest (.bound 3))
          (bit_m (.bound 6) (.bound 7) (.bound 5) (.bound 1) .newest)))))))))

theorem bad_family (hZFC : M.Models ZFC) {E G : M.Domain}
    (h : ∀ n, M.mem n ω → ∃ x c, M.MemberSubset x κ ∧ ClubIn c κ ∧ ¬ Guesses E G n x c) :
    ∃ R, ∀ n, M.mem n ω → ∃ p x c, Rd_entry_d n p R ∧ (∀ t, Rd_entry_d n t R → t = p) ∧
      KPair_d M p x c ∧ M.MemberSubset x κ ∧ ClubIn c κ ∧ ¬ Guesses E G n x c := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  let ρ : Env M 3 := ⟨Fin.cases E (Fin.cases G (fun _ => κ)), fun _ => κ⟩
  have sat n p : badSchema.denote ρ n p ↔ ∃ x c, KPair_d M p x c ∧
      M.MemberSubset x κ ∧ ClubIn c κ ∧ ¬ Guesses E G n x c := by
    simp only [BinarySchema.read_open, badSchema, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, kpair0_sat_l hZF.1, Formula.satisfies_subset_iff,
      club_sat, Formula.satisfies_neg_iff, Formula.satisfies_existsMem_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, bit_sat hZF.1]
    rfl
  obtain ⟨A, ha⟩ := ZF.exists_powerSet hZF κ
  obtain ⟨P, hp⟩ := ZF.exists_cartesianProduct hZF I A A
  obtain ⟨R, hr, hs⟩ := ZFC.uniformize_formula_l I hZFC badSchema ρ (X := ω) (Y := P) (by
    intro n hn
    obtain ⟨x, c, hx, hc, hbad⟩ := h n hn
    obtain ⟨p, he⟩ := I.total x c
    exact ⟨p, (hp p).mpr ⟨x, (ha x).mpr hx, c, (ha c).mpr hc.1, he⟩,
      (sat n p).mpr ⟨x, c, he, hx, hc, hbad⟩⟩)
  refine ⟨R, fun n hn => ?_⟩
  obtain ⟨p, _, he⟩ := hr.2.2 n hn
  obtain ⟨x, c, hxc⟩ := (sat n p).mp (hs n p he)
  exact ⟨p, x, c, he, fun t ht => hr.1.2 n t p ht he, hxc⟩

def Coded (E R ω γ : M.Domain) : Prop :=
  ∃ n p x c β q, M.mem n ω ∧ Rd_entry_d n p R ∧ KPair_d M p x c ∧
    M.mem β x ∧ KPair_d M q β n ∧ Rd_entry_d q γ E

def codeSchema : UnarySchema 3 where
  -- In the matrix the last six binders are n,p,x,c,β,q.
  code := closedₛ .existsE (.existsE (.existsE (.existsE (.existsE (.existsE
    (.conj (.mem (.bound 5) (.bound 9))
    (.conj (rd_entry0_m (.bound 5) (.bound 4) (.bound 8))
    (.conj (kpair0_m (.bound 4) (.bound 3) (.bound 2))
    (.conj (.mem (.bound 1) (.bound 3))
    (.conj (kpair0_m .newest (.bound 1) (.bound 5))
      (rd_entry0_m .newest (.bound 6) (.bound 7))))))))))))

theorem code_targets (hZF : M.Models ZF) (E R ω κ : M.Domain) :
    ∃ x, M.MemberSubset x κ ∧ ∀ γ, M.mem γ κ → (M.mem γ x ↔ Coded E R ω γ) := by
  let ρ : Env M 3 := ⟨Fin.cases E (Fin.cases R (fun _ => ω)), fun _ => ω⟩
  obtain ⟨x, hx⟩ := ZF.separation_exists_d hZF codeSchema ρ κ
  refine ⟨x, fun z hz => ((hx z).mp hz).1, fun γ hγ => ?_⟩
  rw [hx, and_iff_right hγ]
  simp only [codeSchema, UnarySchema.read_open, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff, rd_entry0_sat_l hZF.1, kpair0_sat_l hZF.1]
  rfl


def outputQuery : Delta0UnarySchema 2 where
  code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
  delta0 := deltaₛ rd_entry0_delta_l ..

theorem hull_output (hE : Extensional M) (s : S1_sub_d X U) (hu : M.TransitiveSet U)
    {R a b : M.Domain} (hr : M.mem R X) (ha : M.mem a X)
    (he : Rd_entry_d a b R) (uniq : ∀ t, Rd_entry_d a t R → t = b) : M.mem b X := by
  obtain ⟨t, ht, hv⟩ := hull_pick s hu ha hr outputQuery (fun t => Rd_entry_d a t R)
    (by
      intro ρ h₁ h₂
      rw [← h₁, ← h₂]
      exact rd_entry0_sat_l hE ρ (.bound 1) .newest (.bound 2))
    ⟨b, (rd_entry_transitive_l hu (s.subset _ hr) he).2, he⟩
  exact uniq t hv ▸ ht

def pairQuery : Delta0UnarySchema 2 where
  code := closedₛ kpair0_m .newest (.bound 1) (.bound 2)
  delta0 := deltaₛ kpair0_delta_l ..

theorem hull_pair (hE : Extensional M) (s : S1_sub_d X U) (hu : M.TransitiveSet U)
    {q a b : M.Domain} (ha : M.mem a X) (hb : M.mem b X)
    (hq : M.mem q U) (he : KPair_d M q a b) : M.mem q X := by
  obtain ⟨p, hp, hv⟩ := hull_pick s hu ha hb pairQuery (fun p => KPair_d M p a b)
    (by
      intro ρ h₁ h₂
      rw [← h₁, ← h₂]
      exact kpair0_sat_l hE ρ .newest (.bound 1) (.bound 2)) ⟨q, hq, he⟩
  exact kpair_unique_l M hE hv he ▸ hp

def rightQuery : Delta0UnarySchema 2 where
  code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem .newest
    (kpair0_m (.bound 3) .newest (.bound 2)))
  delta0 := deltaₛ .existsMem _ (.existsMem _ (kpair0_delta_l ..))

theorem hull_right (hE : Extensional M) (s : S1_sub_d X U) (hu : M.TransitiveSet U)
    {p a b : M.Domain} (hp : M.mem p X) (he : KPair_d M p a b) : M.mem b X := by
  obtain ⟨v, hv, hb⟩ := (kpair_union_l M he b).mpr (.inr rfl)
  obtain ⟨u, hu', ha⟩ := (kpair_union_l M he a).mpr (.inl rfl)
  obtain ⟨y, hy, _, _, z, _, hz⟩ := hull_pick s hu hp hp rightQuery
    (fun y => ∃ t, M.mem t p ∧ ∃ z, M.mem z t ∧ KPair_d M p z y)
    (by
      intro ρ h₁ _
      rw [← h₁]
      simp only [rightQuery, Definitional.ClosedFormula.erase_of_open, Formula.satisfies_existsMem_iff, kpair0_sat_l hE]
      rfl)
    ⟨b, hu v (hu p (s.subset _ hp) v hv) b hb, u, hu', a, ha, he⟩
  exact (kpair_injective_l M hz he).2 ▸ hy

/-- A single column works. The hull contains the pairing map and the
internal family of alleged counterexamples. Consequently its trace
belongs to every counterclub, including the column chosen after collapse. -/
theorem good_column (hZFC : M.Models ZFC) (all : ∀ x : M.Domain, L_d x)
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ ω) :
    ∃ E G n, M.mem n ω ∧ ∀ x c, M.MemberSubset x κ → ClubIn c κ → Guesses E G n x c := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  have hw := ZF.omega_cardinal_l I hZF hω
  obtain ⟨T, hT⟩ := ZF.exists_identityBijection hZF I ω
  have hwκ := (hκ.2 ω hw.1).mpr ⟨T, hT.1⟩
  have hinc := ZF.exists_inclusionInjection hZF I (hκ.1.transitive.memberSubset hwκ)
  obtain ⟨P, hP⟩ := ZF.exists_cartesianProduct hZF I κ ω
  obtain ⟨A, hA⟩ := ZF.exists_identityBijection hZF I κ
  obtain ⟨E, he⟩ := ZF.infinite_product_l I hZF hω ⟨hκ.isCardinal hZF I, hinc⟩
    ⟨A, hA.1⟩ hinc hP
  obtain ⟨G, hg⟩ := numberings hZFC all hω hκ
  refine ⟨E, G, ?_⟩
  apply Classical.byContradiction
  intro hn
  have bad : ∀ n, M.mem n ω → ∃ x c, M.MemberSubset x κ ∧ ClubIn c κ ∧ ¬ Guesses E G n x c := by
    intro n h
    apply Classical.byContradiction
    intro h'
    exact hn ⟨n, h, fun x c hx hc => Classical.byContradiction
      (fun hbad => h' ⟨x, c, hx, hc, hbad⟩)⟩
  obtain ⟨R, hr⟩ := bad_family hZFC bad
  obtain ⟨x, hx, hcode⟩ := code_targets hZF E R ω κ
  obtain ⟨δ, y, X, U, hδ, hωδ, tr, cand, s, hu, heX, hrX, hwX, hd, _⟩ :=
    capture_hull hZFC all hω hκ hx E R
  obtain ⟨j, hj, hnum, hjuniq⟩ := hg δ hδ
  obtain ⟨n, hnω, hyn, hyuniq⟩ := numbered cand hnum
  obtain ⟨p, t, c, hp, hpuniq, htc, _, hc, hbad⟩ := hr n hnω
  have hnX := hwX n hnω
  have hpX := hull_output hZF.1 s hu hrX hnX hp hpuniq
  have hcX := hull_right hZF.1 s hu hpX htc
  have hδc := hc.2.2 δ hδ ⟨ω, hωδ⟩ (hull_cofinal s hu hd hcX hc)
  refine hbad ⟨δ, hδc, fun β hβ => ?_⟩
  obtain ⟨hβκ, hβX⟩ := (hd β).mp hβ
  obtain ⟨q, hq⟩ := I.total β n
  obtain ⟨γ, hγκ, hγ⟩ := he.1.2.2 q ((hP q).mpr ⟨β, hβκ, n, hnω, hq⟩)
  have hqU := (rd_entry_transitive_l hu (s.subset _ heX) hγ).1
  have hqX := hull_pair hZF.1 s hu hβX hnX hqU hq
  have hγX := hull_output hZF.1 s hu heX hqX hγ (fun z hz => he.1.1.2 q z γ hz hγ)
  have hγδ := (hd γ).mpr ⟨hγκ, hγX⟩
  constructor
  · intro hβt
    exact ⟨j, y, q, γ, hj, hyn, hq, hγ, (tr γ).mpr
      ⟨(hcode γ hγκ).mpr ⟨n, p, t, c, β, q, hnω, hp, htc, hβt, hq, hγ⟩, hγδ⟩⟩
  · rintro ⟨j', y', q', γ', hj', hy', hq', hγ', hmem⟩
    have ej := hjuniq _ hj'
    subst j'
    have ey := hyuniq _ hy'
    subst y'
    have eq := kpair_unique_l M hZF.1 hq' hq
    subst q'
    have eg := he.1.1.2 q γ' γ hγ' hγ
    subst γ'
    obtain ⟨m, p', t', c', β', q', _, hp', htc', ht', hq', hγ'⟩ :=
      (hcode γ hγκ).mp ((tr γ).mp hmem).1
    have eq := he.2 q' q γ hγ' hγ
    subst q'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hq'
    have ep := hpuniq _ hp'
    subst p'
    exact (kpair_injective_l M htc' htc).1 ▸ ht'


/-! Assemble an actual sequence, then express the conclusion in the
original membership language. The final sentence has no coding parameters. -/

def Row (E G n δ y : M.Domain) : Prop :=
  ∀ β, M.mem β y ↔ M.mem β δ ∧ Bit E G n δ β

def rowSchema : BinarySchema 3 where
  code := closedₛ .forallE (.iff (.mem .newest (.bound 1)) (.conj (.mem .newest (.bound 2))
    (bit_m (.bound 3) (.bound 4) (.bound 5) (.bound 2) .newest)))

def DiamondSeq (κ P D : M.Domain) : Prop :=
  Fn0_d κ P D ∧
  (∀ δ y, Rd_entry_d δ y D → M.MemberSubset y δ) ∧
  ∀ x c, M.MemberSubset x κ → ClubIn c κ →
    ∃ δ y, M.mem δ c ∧ Rd_entry_d δ y D ∧ Trace x δ y

theorem diamond_sequence (hZFC : M.Models ZFC) (all : ∀ x : M.Domain, L_d x)
    (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) κ ω)
    {P : M.Domain} (hP : M.IsPowerSetOf P κ) : ∃ D, DiamondSeq κ P D := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨E, G, n, _, h⟩ := good_column hZFC all hω hκ
  let ρ : Env M 3 := ⟨Fin.cases E (Fin.cases G (fun _ => n)), fun _ => n⟩
  have sat δ y : rowSchema.denote ρ δ y ↔ Row E G n δ y := by
    simp only [rowSchema, BinarySchema.read_open, Formula.satisfies_forall_iff,
      Formula.satisfies_iff_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      bit_sat hZF.1]
    rfl
  obtain ⟨D, hd, hr⟩ := ZFC.uniformize_formula_l I hZFC rowSchema ρ (X := κ) (Y := P) (by
    intro δ hδ
    let φ : UnarySchema 4 := { code := closedₛ bit_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
    obtain ⟨y, hy⟩ := ZF.separation_exists_d hZF φ (ρ.push δ) δ
    refine ⟨y, (hP y).mpr (fun β hβ => hκ.1.transitive _ hδ _ ((hy β).mp hβ).1),
      (sat δ y).mpr fun β => ?_⟩
    simp only [φ, UnarySchema.read_open] at hy
    exact (hy β).trans (and_congr_right fun _ =>
      bit_sat hZF.1 ((ρ.push δ).push β) (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest))
  have row δ y (he : Rd_entry_d δ y D) := (sat δ y).mp (hr δ y he)
  refine ⟨D, fn0_of_function_l (ZF.modelsKP hZF) hd,
    fun δ y he β hβ => ((row δ y he β).mp hβ).1, fun x c hx hc => ?_⟩
  obtain ⟨δ, hδ, hg⟩ := h x c hx hc
  obtain ⟨y, _, he⟩ := hd.2.2 δ (hc.1 δ hδ)
  refine ⟨δ, y, hδ, he, fun β => (row δ y he β).trans ?_⟩
  exact ⟨fun ht => ⟨(hg β ht.1).mpr ht.2, ht.1⟩, fun ht => ⟨ht.2, (hg β ht.2).mp ht.1⟩⟩

def diamondSeq_m {d} (k P D : Term d) : Formula 1 d :=
  .conj (fn0_m k P D) (.conj
    (.forallE (.forallE (.imp (rd_entry0_m (.bound 1) .newest D.weaken.weaken)
      (Formula.subset .newest (.bound 1)))))
    (.forallE (.forallE (.imp (Formula.subset (.bound 1) k.weaken.weaken)
      (.imp (club_m .newest k.weaken.weaken)
        (.existsE (.existsE (.conj (.mem (.bound 1) (.bound 2))
          (.conj (rd_entry0_m (.bound 1) .newest D.weaken.weaken.weaken.weaken)
            (.forallE (.iff (.mem .newest (.bound 1))
              (.conj (.mem .newest (.bound 4)) (.mem .newest (.bound 2))))))))))))))
derive_free_closed diamondSeq_m

theorem diamondSeq_sat (he : Extensional M) {d} (ρ : Env M d) (k P D : Term d) :
    Formula.satisfies ρ (diamondSeq_m k P D) ↔ DiamondSeq (k.eval ρ) (P.eval ρ) (D.eval ρ) := by
  simp only [diamondSeq_m, Formula.satisfies_conj_iff, fn0_sat_l he,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, rd_entry0_sat_l he,
    Formula.satisfies_subset_iff, club_sat, Formula.satisfies_exists_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_iff_iff, Definitional.Term.eval_weaken]
  rfl

/-- Existential form includes the internal ω, ω₁, power set and sequence. -/
def diamond_m : Formula 1 0 :=
  .existsE (.existsE (.existsE (.existsE
    (.conj (Formula.isOmega (.bound 3))
    (.conj (hartogs_m kpair_convention_l (.bound 2) (.bound 3))
    (.conj (Formula.isPowerSet (.bound 1) (.bound 2))
      (diamondSeq_m (.bound 2) (.bound 1) .newest)))))))
derive_free_closed diamond_m

def diamondSentence : Sentence := ⟨diamond_m, diamond_m_freeClosed⟩
def diamondInL : Sentence := ⟨l_rel_m diamond_m, l_rel_closed_l _ diamond_m_freeClosed⟩

theorem diamond_sat (hZF : M.Models ZF) (ρ : Env M 0) :
    Formula.satisfies ρ diamond_m ↔
      ∃ ω κ P D, M.IsOmega ω ∧ M.IsHartogsNumber (kp_pair_l (ZF.modelsKP hZF)) κ ω ∧
        M.IsPowerSetOf P κ ∧ DiamondSeq κ P D := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  simp only [diamond_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_isOmega_iff, hartogs_m, Structure.IsHartogsNumber,
    Formula.satisfies_isOrdinal_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_iff_iff, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_cardinalLessOrEqual_iff I hZF.1, Formula.satisfies_isPowerSet_iff,
    diamondSeq_sat hZF.1]
  rfl

theorem diamond_zfl (h : M.Models ZFL) : M.SatisfiesSentence diamondSentence := by
  have hZF : M.Models ZF := ⟨h.1, fun s hs => h.2 s (.zf hs)⟩
  have hvl : M.SatisfiesSentence Axioms.vl_axiom := h.2 _ .constructible
  let hZFC := js_zfc_l hZF hvl
  obtain ⟨ω, hw, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l hZF)
  obtain ⟨κ, hk⟩ := ZF.exists_hartogsNumber hZF (kp_pair_l (ZF.modelsKP hZF)) ω
  obtain ⟨P, hp⟩ := ZF.exists_powerSet hZF κ
  have hall := (vl_sat_l (ZF.modelsKP hZF) (fun _ => κ)).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp hvl (fun _ => κ))
  obtain ⟨D, hd⟩ := diamond_sequence hZFC hall hw hk hp
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (diamond_sat hZF ⟨Fin.elim0, f⟩).mpr ⟨ω, κ, P, D, hw, hk, hp, hd⟩

theorem diamond_in_L (hZF : M.Models ZF) :
    (l_model_l (ZF.models_kpi_l hZF)).SatisfiesSentence diamondSentence :=
  diamond_zfl (l_model_zfl_l hZF)

theorem diamond_relativized (hZF : M.Models ZF) : M.SatisfiesSentence diamondInL := by
  let hM := ZF.models_kpi_l hZF
  let N := l_model_l hM
  let f := fun _ : FreeVarId => Classical.choice N.nonempty
  have h := (Structure.satisfiesSentence_iff N diamondSentence).mp (diamond_in_L hZF) f
  have tr := (l_rel_sat_l hM diamond_m ⟨Fin.elim0, f⟩).mp h
  rw [Structure.satisfiesSentence_iff]
  intro g
  exact (Formula.closed_env_l (l_rel_m diamond_m) (l_rel_closed_l _ diamond_m_freeClosed)
    (funext fun i => Fin.elim0 i)).mp tr

theorem diamond_derives : Derives ZFL diamondSentence :=
  of_models (.zf .extensionality) fun _ => diamond_zfl

theorem diamond_in_L_derives : Derives ZF diamondInL :=
  of_models .extensionality fun _ => diamond_relativized

end InfinitaryCombinatorics.Jensen
