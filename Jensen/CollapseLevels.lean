import Thinning

/-! Locate the last level without an injection from δ to κ, simultaneously
for every δ below the Hartogs number of κ. The hierarchy equation supplies
a predecessor without any external well-foundedness assumption. -/
noncomputable section
namespace InfinitaryCombinatorics.Jensen.CollapseLevels
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} {ω κ θ δ a b c : M.Domain}

def Fits (h : M.Models ZF) (κ δ b : M.Domain) : Prop :=
  ∃ U, Jh_value_d b U ∧ ∃ i, M.mem i U ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP h)) i δ κ

def Cut (h : M.Models ZF) (κ δ a : M.Domain) : Prop :=
  ∀ b, M.IsOrdinal b → (Fits h κ δ b ↔ M.mem a b)

def fits_m {n} (k d b : Term n) : Formula 1 n :=
  .existsE <| .conj (jh_value_m b.weaken .newest) <| Formula.existsMem .newest <|
    Formula.isInjectionFromTo kpair_convention_l .newest d.weaken.weaken k.weaken.weaken
derive_free_closed fits_m

def cut_m {n} (k d a : Term n) : Formula 1 n :=
  .forallE <| .imp (Formula.isOrdinal .newest) <|
    .iff (fits_m k.weaken d.weaken .newest) (.mem a.weaken .newest)
derive_free_closed cut_m

theorem fits_sat (h : M.Models ZF) {n} (ρ : Env M n) (k d b : Term n) :
    Formula.satisfies ρ (fits_m k d b) ↔ Fits h (k.eval ρ) (d.eval ρ) (b.eval ρ) := by
  simp only [fits_m,Fits,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    jh_value_sat_l,Formula.satisfies_existsMem_iff,
    Formula.satisfies_isInjectionFromTo_iff (kp_pair_l (ZF.modelsKP h)) h.1,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

theorem cut_sat (h : M.Models ZF) {n} (ρ : Env M n) (k d a : Term n) :
    Formula.satisfies ρ (cut_m k d a) ↔ Cut h (k.eval ρ) (d.eval ρ) (a.eval ρ) := by
  simp only [cut_m,Cut,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_isOrdinal_iff,Formula.satisfies_mem_iff,
    fits_sat h,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

/-- Include all elements of both ordinals in a small hull so that its
collapse fixes both parameters of the injection query. -/
theorem bounded_fit (hZFC : M.Models ZFC) (all : ∀ x : M.Domain, L_d x)
    (hw : M.IsOmega ω)
    (hk : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ)
    (ht : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) θ κ)
    (hδ : M.mem δ θ) :
    ∃ b, M.mem b θ ∧ Fits (ZFC.models_zf_l hZFC) κ δ b := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  let hM := ZF.models_kpi_l hZF
  have hd := ht.1.mem hδ
  obtain ⟨G, hG⟩ := ZF.exists_identityBijection hZF I κ
  have hsmall := (ht.2 δ hd).mp hδ
  obtain ⟨i, hi⟩ := hsmall
  obtain ⟨a, V, ha, hv⟩ := l_finite_bound_l hM (n := 3)
    (Fin.cases δ (Fin.cases κ (fun _ => i))) (fun _ => all _)
  have tr := jh_value_transitive_l hM ha.2
  obtain ⟨A, hA⟩ := KP.exists_unionOfTwo hKP δ κ
  obtain ⟨D, hD⟩ := KP.exists_insert hKP A δ
  obtain ⟨T, hT⟩ := KP.exists_insert hKP D κ
  have hav : M.MemberSubset A V := fun z hz =>
    ((hA z).mp hz).elim (tr δ (hv 0) z) (tr κ (hv 1) z)
  have hdv : M.MemberSubset D V := fun z hz =>
    ((hD z).mp hz).elim (hav z) (fun e => e ▸ hv 0)
  have htv : M.MemberSubset T V := fun z hz =>
    ((hT z).mp hz).elim (hdv z) (fun e => e ▸ hv 1)
  have hsz := ZF.infinite_union_two_l I hZF hw hk ⟨i, hi⟩ ⟨G, hG.1⟩ hA
  obtain ⟨X, s, htx, R, hR⟩ := Internal.s1_hull_l I hZFC hw hk ⟨δ, hv 0⟩ htv
    (ZF.infinite_insert_l I hZF hw hk (ZF.infinite_insert_l I hZF hw hk hsz hD) hT)
  obtain ⟨b, H, F, hb, hf, ⟨S, hS⟩, fix⟩ := jc_bounded_condensation_l hM ha.1 ha.2 s
  have hdx : M.MemberSubset D X := fun z hz => htx z ((hT z).mpr (.inl hz))
  have hax : M.MemberSubset A X := fun z hz => hdx z ((hD z).mpr (.inl hz))
  have hde := fix δ hd.transitive (fun z hz => hax z ((hA z).mpr (.inl hz)))
    δ (hdx δ ((hD δ).mpr (.inr rfl))) (fun _ h => h)
  have hwe := fix κ hk.1.1.transitive (fun z hz => hax z ((hA z).mpr (.inr hz)))
    κ (htx κ ((hT κ).mpr (.inr rfl))) (fun _ h => h)
  have hbw := ZF.exists_compositionInjection hZF I hS hR
  exact ⟨b, (ht.2 b hb.1).mpr hbw, H, hb.2,
    (collapse_injections hKP s tr (jh_value_transitive_l hM hb.2) hf hde hwe).mp ⟨i, hv 2, hi⟩⟩

/-- Minimize among internal levels. The hierarchy equation puts the
first injection into the rudimentary step at a strictly earlier index. -/
theorem cut_of_fit (h : M.Models ZF) (ht : M.IsOrdinal θ)
    (hw : ∃ b, M.mem b θ ∧ Fits h κ δ b) :
    ∃ a, M.mem a θ ∧ Cut h κ δ a := by
  let hKP := ZF.modelsKP h
  let hM := ZF.models_kpi_l h
  let φ : UnarySchema 2 := {code := closedₛ fits_m (.bound 1) (.bound 2) .newest}
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => δ),fun _ => κ⟩
  obtain ⟨D,hd⟩ := ZF.separation_exists_d h φ ρ θ
  have eq (b) : M.mem b D ↔ M.mem b θ ∧ Fits h κ δ b := by
    rw [hd]
    simp only [φ,UnarySchema.read_open,fits_sat h]
    rfl
  obtain ⟨t,hw⟩ := hw
  obtain ⟨b,hb,hmin⟩ := KP.mem_minimal_exists_d hKP ⟨t,(eq t).mpr hw⟩
  obtain ⟨hbt,U,hu,i,hi,hinj⟩ := (eq b).mp hb
  obtain ⟨a,hab,V,hv,Z,hz,hi'⟩ := (jh_value_equation_l hM hu i).mp hi
  refine ⟨a,ht.transitive b hbt a hab,fun c hc => ⟨fun hf => ?_,fun hac => ?_⟩⟩
  · rcases Structure.IsOrdinal.trichotomy h.1 (ht.mem hbt) hc (KP.difference_exists_d hKP)
      (KP.intersection_exists_d hKP b c) with he | hbc | hcb
    · exact (he a).mp hab
    · exact hc.transitive b hbc a hab
    · exact (hmin c ((eq c).mpr ⟨ht.transitive _ hbt _ hcb,hf⟩) hcb).elim
  · obtain ⟨W,hw⟩ := jh_value_exists_l hM c
    exact ⟨W,hw,i,(jh_value_equation_l hM hw i).mpr ⟨a,hac,V,hv,Z,hz,hi'⟩,hinj⟩

theorem cut_unique (h : M.Models ZF) (ha : M.IsOrdinal a) (hb : M.IsOrdinal b)
    (x : Cut h κ δ a) (y : Cut h κ δ b) : a = b := by
  let hKP := ZF.modelsKP h
  rcases Structure.IsOrdinal.trichotomy h.1 ha hb (KP.difference_exists_d hKP)
    (KP.intersection_exists_d hKP a b) with he | hab | hba
  · exact h.1.eq_of_same_members _ _ he
  · exact (KP.mem_irrefl_d hKP b ((y b hb).mp ((x b hb).mpr hab))).elim
  · exact (KP.mem_irrefl_d hKP a ((x a ha).mp ((y a ha).mpr hba))).elim

def Levels (h : M.Models ZF) (κ θ : M.Domain) : Prop :=
  ∃ F, Fn0_d θ θ F ∧ ∀ δ a, Rd_entry_d δ a F → Cut h κ δ a

theorem levels (hZFC : M.Models ZFC) (all : ∀ x : M.Domain, L_d x)
    (hw : M.IsOmega ω)
    (hk : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ)
    (ht : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) θ κ) :
    Levels (ZFC.models_zf_l hZFC) κ θ := by
  let h := ZFC.models_zf_l hZFC
  let φ : BinarySchema 2 :=
    {code := closedₛ .conj (.mem .newest (.bound 3)) (cut_m (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => θ),fun _ => κ⟩
  have sat (d a) : φ.denote ρ d a ↔ M.mem a θ ∧ Cut h κ d a := by
    simp only [φ,BinarySchema.read_open,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      cut_sat h]
    rfl
  obtain ⟨F,hf,hg⟩ := ZF.exists_setFunctionFromTo_of_denote h (kp_pair_l (ZF.modelsKP h))
    φ ρ (source := θ) (target := θ)
    (by
      intro d hd
      obtain ⟨a,ha⟩ := cut_of_fit h ht.1 (bounded_fit hZFC all hw hk ht hd)
      exact ⟨a,(sat d a).mpr ha⟩)
    (by
      intro d _ a b ha hb
      obtain ⟨ha,ha'⟩ := (sat d a).mp ha
      obtain ⟨hb,hb'⟩ := (sat d b).mp hb
      exact cut_unique h (ht.1.mem ha) (ht.1.mem hb) ha' hb')
    (fun _ _ _ hx => ((sat _ _).mp hx).1)
  exact ⟨F,fn0_of_function_l (ZF.modelsKP h) hf,fun d a he =>
    ((sat _ _).mp ((hg d a).mp he).2).2⟩

/-- Closure points of an arbitrary internal endomorphism of κ⁺, above κ.
The hull contains κ pointwise, the graph, and the requested lower bound. -/
theorem closure_club (hZFC : M.Models ZFC) (all : ∀ x : M.Domain, L_d x)
    (hw : M.IsOmega ω)
    (hk : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ)
    (ht : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) θ κ)
    {F : M.Domain} (hf : Fn0_d θ θ F) :
    ∃ C, ClubIn C θ ∧ ∀ δ, M.mem δ C → M.mem κ δ ∧
      ∀ i, M.mem i δ → ∃ j, M.mem j δ ∧ Rd_entry_d i j F := by
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  let hM := ZF.models_kpi_l hZF
  let φ : UnarySchema 2 := {
    code := closedₛ .conj (.mem (.bound 1) .newest)
      (Formula.forallMem .newest (Formula.existsMem (.bound 1)
        (rd_entry0_m (.bound 1) .newest (.bound 4)))) }
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => F),fun _ => κ⟩
  obtain ⟨C,hC⟩ := ZF.separation_exists_d hZF φ ρ θ
  have spec (d) : M.mem d C ↔ M.mem d θ ∧ M.mem κ d ∧
      ∀ i, M.mem i d → ∃ j, M.mem j d ∧ Rd_entry_d i j F := by
    rw [hC]
    simp only [φ,UnarySchema.read_open,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,rd_entry0_sat_l hZF.1]
    rfl
  refine ⟨C,⟨fun d hd => ((spec d).mp hd).1,?_,?_⟩,fun d hd => ((spec d).mp hd).2⟩
  case refine_2 =>
    rintro d hd ⟨z,hz⟩ hco
    obtain ⟨b,hb,hb',_⟩ := hco z hz
    refine (spec d).mpr ⟨hd,(ht.1.mem hd).transitive b hb κ ((spec b).mp hb').2.1,?_⟩
    intro i hi
    obtain ⟨a,ha,ha',hia⟩ := hco i hi
    obtain ⟨j,hj,he⟩ := ((spec a).mp ha').2.2 i hia
    exact ⟨j,(ht.1.mem hd).transitive _ ha _ hj,he⟩
  intro x hx
  obtain ⟨G,hG⟩ := ZF.exists_identityBijection hZF I κ
  have hkt := (ht.2 κ hk.1.1).mpr ⟨G,hG.1⟩
  obtain ⟨P,hP⟩ := ZF.exists_cartesianProduct hZF I θ κ
  obtain ⟨K,hK⟩ := ZF.exists_powerSet hZF P
  obtain ⟨a,V,ha,hV⟩ := l_finite_bound_l hM (n := 4)
    (Fin.cases θ (Fin.cases x (Fin.cases F (fun _ => K)))) (fun _ => all _)
  have hv := jh_value_transitive_l hM ha.2
  have hkV := hv θ (hV 0) κ hkt
  obtain ⟨A,hA⟩ := KP.exists_insert hKP κ κ
  obtain ⟨D,hD⟩ := KP.exists_insert hKP A x
  obtain ⟨T,hT⟩ := KP.exists_insert hKP D F
  have hav : M.MemberSubset A V := fun z hz =>
    ((hA z).mp hz).elim (hv κ hkV z) (fun e => e ▸ hkV)
  have hdv : M.MemberSubset D V := fun z hz =>
    ((hD z).mp hz).elim (hav z) (fun e => e ▸ hV 1)
  have htv : M.MemberSubset T V := fun z hz =>
    ((hT z).mp hz).elim (hdv z) (fun e => e ▸ hV 2)
  have hsz := ZF.infinite_insert_l I hZF hw hk (ZF.infinite_insert_l I hZF hw hk
    (ZF.infinite_insert_l I hZF hw hk ⟨G,hG.1⟩ hA) hD) hT
  obtain ⟨X,s,htx,hsize⟩ := Internal.s1_hull_l I hZFC hw hk ⟨θ,hV 0⟩ htv hsz
  have hdx : M.MemberSubset D X := fun z hz => htx z ((hT z).mpr (.inl hz))
  have hax : M.MemberSubset A X := fun z hz => hdx z ((hD z).mpr (.inl hz))
  have hkX : M.MemberSubset κ X := fun z hz => hax z ((hA z).mpr (.inl hz))
  have hkx := hax κ ((hA κ).mpr (.inr rfl))
  obtain ⟨δ,hd⟩ := KP.intersection_exists_d hKP θ X
  have hdX : M.MemberSubset δ X := fun z hz => ((hd z).mp hz).2
  have hdk : M.MemberSubset δ θ := fun z hz => ((hd z).mp hz).1
  have htr : M.TransitiveSet δ := by
    intro α hα β hβ
    have hαθ := hdk α hα
    obtain ⟨j, hj⟩ := (ht.2 α (ht.1.mem hαθ)).mp hαθ
    have hjK : M.mem j K := by
      refine (hK j).mpr fun q hq => ?_
      obtain ⟨u, v, huv⟩ := hj.1.1.1 q hq
      have he : M.PairMember I u v j := ⟨q, huv, hq⟩
      exact (hP q).mpr ⟨u, ht.1.transitive α hαθ u (hj.1.input_mem_of_pairMember he),
        v, hj.1.output_mem_of_pairMember he, huv⟩
    exact (hd β).mpr ⟨ht.1.transitive α hαθ β hβ,
      hull_downward hKP s hv hkx hkX (hdX α hα) ⟨j, hv K (hV 3) j hjK, hj⟩ β hβ⟩
  have hdo := KP.ordinal_of_transitive_l hKP htr (fun z hz => ht.1.mem (hdk z hz))
  obtain ⟨R, hR⟩ := ZF.exists_inclusionInjection hZF I hdX
  obtain ⟨S, hS⟩ := hsize
  have hδθ := (ht.2 δ hdo).mpr (ZF.exists_compositionInjection hZF I hR hS)
  refine ⟨δ,hδθ,(spec δ).mpr ⟨hδθ,(hd κ).mpr ⟨hkt,hkx⟩,?_⟩,
    (hd x).mpr ⟨hx,hdx x ((hD x).mpr (.inr rfl))⟩⟩
  intro i hi
  obtain ⟨j,hj,he⟩ := hf.2.1 i (hdk i hi)
  exact ⟨j,(hd j).mpr ⟨hj,hull_output hZF.1 s hv (htx F ((hT F).mpr (.inr rfl)))
    (hdX i hi) he (fun w hw => hf.2.2 i (hdk i hi) w (hf.bound_l hw).2 j hj hw he)⟩,he⟩

def Step (h : M.Models ZF) (κ b t : M.Domain) : Prop :=
  M.mem b t ∧ Fits h κ b t ∧ ∃ U, Jh_value_d b U ∧ ¬ M.mem t U

def step_m {n} (k b t : Term n) : Formula 1 n :=
  .conj (.mem b t) <| .conj (fits_m k b t) <|
    .existsE <| .conj (jh_value_m b.weaken .newest) (.neg (.mem t.weaken .newest))
derive_free_closed step_m

theorem step_sat (h : M.Models ZF) {n} (ρ : Env M n) (k b t : Term n) :
    Formula.satisfies ρ (step_m k b t) ↔ Step h (k.eval ρ) (b.eval ρ) (t.eval ρ) := by
  simp only [step_m,Step,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    fits_sat h,Formula.satisfies_exists_iff,jh_value_sat_l,Formula.satisfies_neg_iff,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

theorem step_exists (hZFC : M.Models ZFC) (hw : M.IsOmega ω)
    (hk : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ)
    (ht : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) θ κ)
    (hb : M.mem b θ) (ha : M.mem a θ) (hc : Cut (ZFC.models_zf_l hZFC) κ b a) :
    ∃ t, M.mem t θ ∧ Step (ZFC.models_zf_l hZFC) κ b t := by
  let h := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP h
  let I := kp_pair_l hKP
  obtain ⟨U,hu⟩ := jh_value_exists_l (ZF.models_kpi_l h) b
  have small (x) (hx : M.mem x θ) := (ht.2 x (ht.1.mem hx)).mp hx
  have hU := jh_cardinal_bound_l hZFC hw hk (ht.1.mem hb) (small b hb) hu
  obtain ⟨B,hB⟩ := KP.exists_insert hKP b b
  obtain ⟨A,hA⟩ := KP.exists_insert hKP a a
  obtain ⟨W,hW⟩ := KP.exists_unionOfTwo hKP A B
  obtain ⟨T,hT⟩ := KP.exists_unionOfTwo hKP W U
  have hWk := ZF.infinite_union_two_l I h hw hk
    (ZF.infinite_insert_l I h hw hk (small a ha) hA)
    (ZF.infinite_insert_l I h hw hk (small b hb) hB) hW
  obtain ⟨g,hg⟩ := ZF.infinite_union_two_l I h hw hk hWk hU hT
  have ex : ∃ t, M.mem t θ ∧ ¬ M.mem t T := by
    apply Classical.byContradiction
    intro hn
    have sub : M.MemberSubset θ T := fun t ht => Classical.byContradiction fun h =>
      hn ⟨t,ht,h⟩
    obtain ⟨j,hj⟩ := ZF.exists_inclusionInjection h I sub
    exact ht.not_cardinalLessOrEqual hKP (ZF.exists_compositionInjection h I hj hg)
  obtain ⟨t,ht',hn⟩ := ex
  have above (x) (hx : M.mem x θ) (hno : ¬ (M.mem t x ∨ t = x)) : M.mem x t := by
    rcases ht.1.wellOrder.linear.compare t ht' x hx with he | htx | hxt
    · exact (hno (.inr (h.1.eq_of_same_members _ _ he))).elim
    · exact (hno (.inl htx)).elim
    · exact hxt
  have hnt : ¬ M.mem t W := fun h => hn ((hT t).mpr (.inl h))
  exact ⟨t,ht',above b hb (fun v => hnt ((hW t).mpr (.inr ((hB t).mpr v)))),
    (hc t (ht.1.mem ht')).mpr (above a ha (fun v => hnt ((hW t).mpr (.inl ((hA t).mpr v))))),
    U,hu,fun v => hn ((hT t).mpr (.inr v))⟩

/-- A club of limit δ above κ on which the ordinals with injections
into κ appearing in Jδ are exactly the ordinals below δ. -/
def ClubLevels (h : M.Models ZF) (κ θ : M.Domain) : Prop :=
  ∃ C, ClubIn C θ ∧ ∀ δ, M.mem δ C → M.mem κ δ ∧ CofinalIn δ δ ∧
    ∀ b, M.IsOrdinal b → (Fits h κ b δ ↔ M.mem b δ)

theorem club_levels (hZFC : M.Models ZFC) (all : ∀ x : M.Domain, L_d x)
    (hw : M.IsOmega ω)
    (hk : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω κ)
    (ht : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) θ κ) :
    ClubLevels (ZFC.models_zf_l hZFC) κ θ := by
  let h := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP h
  let hM := ZF.models_kpi_l h
  let I := kp_pair_l hKP
  obtain ⟨F,hf,hcut⟩ := levels hZFC all hw hk ht
  let φ : BinarySchema 1 := {code := closedₛ step_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => κ,fun _ => κ⟩
  have sat (b t) : φ.denote ρ b t ↔ Step h κ b t := by
    simp only [φ,BinarySchema.read_open,step_sat h]
    rfl
  obtain ⟨G,hg,hsg⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := θ) (Y := θ) (by
    intro b hb
    obtain ⟨a,ha,he⟩ := hf.2.1 b hb
    obtain ⟨t,ht',hs⟩ := step_exists hZFC hw hk ht hb ha (hcut _ _ he)
    exact ⟨t,ht',(sat b t).mpr hs⟩)
  obtain ⟨C,hC,hs⟩ := closure_club hZFC all hw hk ht (fn0_of_function_l hKP hg)
  refine ⟨C,hC,fun δ hd => ?_⟩
  have ho := ht.1.mem (hC.1 δ hd)
  have nextLevel (b) (hb : M.mem b δ) : ∃ t, M.mem t δ ∧ Step h κ b t := by
    obtain ⟨t,ht',he⟩ := (hs δ hd).2 b hb
    exact ⟨t,ht',(sat _ _).mp (hsg b t he)⟩
  refine ⟨(hs δ hd).1,?_,fun b hb => ⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨t,ht',hxt,_⟩ := nextLevel x hx
    exact ⟨t,ht',ht',hxt⟩
  · rintro ⟨U,hu,i,hi,hinj⟩
    -- The graph belongs to some earlier level. A missing ordinal for
    -- that level cannot be an input to any graph in it.
    obtain ⟨a,ha,V,hv,Z,hz,hi'⟩ := (jh_value_equation_l hM hu i).mp hi
    obtain ⟨t,ht',hat,_⟩ := nextLevel a ha
    obtain ⟨y,hy,_,_,W,hw',hny⟩ := nextLevel t ht'
    have hiW := (jh_value_equation_l hM hw' i).mpr ⟨a,hat,V,hv,Z,hz,hi'⟩
    have hn : ¬ M.mem y b := by
      intro hyb
      obtain ⟨v,_,he⟩ := hinj.1.2.2 y hyb
      exact hny (rd_entry_transitive_l (jh_value_transitive_l hM hw') hiW he).1
    rcases Structure.IsOrdinal.trichotomy h.1 ho hb (KP.difference_exists_d hKP)
      (KP.intersection_exists_d hKP δ b) with eq | hdb | hbd
    · exact (hn ((eq y).mp hy)).elim
    · exact (hn (hb.transitive _ hdb _ hy)).elim
    · exact hbd
  · intro hbd
    obtain ⟨t,ht',_,⟨U,hu,i,hi,hinj⟩,_⟩ := nextLevel b hbd
    obtain ⟨V,hv⟩ := jh_value_exists_l hM δ
    exact ⟨V,hv,i,jh_value_mono_l hM (ho.transitive t ht') hu hv i hi,hinj⟩

/-- Restrict the graph by intersecting it with δ × κ inside the same
rudimentarily closed level. -/
theorem restrict_fit (h : M.Models ZF) (ha : M.IsOrdinal a) (hb : M.IsOrdinal b)
    (hkd : M.mem κ δ) (hdb : M.mem δ b) (hf : Fits h κ b a) : Fits h κ δ a := by
  let hKP := ZF.modelsKP h
  let hM := ZF.models_kpi_l h
  obtain ⟨U,hu,i,hi,hinj⟩ := hf
  have ht := jh_value_transitive_l hM hu
  have hr := jh_value_closed_l hM ha hu
  have fn := fn0_of_function_l hKP hinj.1
  obtain ⟨v,_,he⟩ := fn.2.1 δ hdb
  have hd := (rd_entry_transitive_l ht hi he).1
  obtain ⟨P,hp,hP⟩ := hr.exists_l hKP .prod hd (ht δ hd κ hkd) hd
  obtain ⟨D,hD,hD'⟩ := hr.exists_l hKP .diff hi hp hi
  obtain ⟨G,hG,hG'⟩ := hr.exists_l hKP .diff hi hD hi
  have eq (p) : M.mem p G ↔ M.mem p i ∧ M.mem p P := by
    rw [hG' p]
    change M.mem p i ∧ ¬ M.mem p D ↔ _
    rw [hD' p]
    change M.mem p i ∧ ¬ (M.mem p i ∧ ¬ M.mem p P) ↔ _
    exact ⟨fun ⟨u,w⟩ => ⟨u,Classical.byContradiction fun v => w ⟨u,v⟩⟩,
      fun ⟨u,w⟩ => ⟨u,fun v => v.2 w⟩⟩
  have sub (x y) (hxy : Rd_entry_d x y G) : Rd_entry_d x y i := by
    obtain ⟨p,hp,hg⟩ := hxy
    exact ⟨p,hp,((eq p).mp hg).1⟩
  have g : Fn0_d δ κ G := by
    refine ⟨?_,?_,fun x hx y hy z hz hxy hxz =>
      fn.2.2 _ (hb.transitive δ hdb x hx) _ hy _ hz (sub _ _ hxy) (sub _ _ hxz)⟩
    · intro p hg
      obtain ⟨x,y,hx,hy,hxy⟩ := (hP p).mp ((eq p).mp hg).2
      exact ⟨x,hx,y,hy,hxy⟩
    · intro x hx
      obtain ⟨y,hy,p,hxy,hpi⟩ := fn.2.1 x (hb.transitive _ hdb x hx)
      exact ⟨y,hy,p,hxy,(eq p).mpr ⟨hpi,(hP p).mpr ⟨x,y,hx,hy,hxy⟩⟩⟩
  exact ⟨U,hu,G,hG,fn0_function_l hKP g,fun x y z hx hy =>
    hinj.2 x y z (sub _ _ hx) (sub _ _ hy)⟩

/-- Between a club point δ and its last non-collapsing stage, the
initial segment of ordinals injectable into κ is constant. -/
theorem stable (h : M.Models ZF) (hd : M.IsOrdinal δ) (hk : M.mem κ δ)
    (hbase : ∀ x, M.IsOrdinal x → (Fits h κ x δ ↔ M.mem x δ))
    (hb : M.IsOrdinal b) (hn : ¬ Fits h κ δ b)
    (hle : M.MemberSubset δ b) :
    ∀ x, M.IsOrdinal x → (Fits h κ x b ↔ M.mem x δ) := by
  let hKP := ZF.modelsKP h
  let hM := ZF.models_kpi_l h
  intro x hx
  constructor
  · intro hf
    rcases Structure.IsOrdinal.trichotomy h.1 hd hx (KP.difference_exists_d hKP)
      (KP.intersection_exists_d hKP δ x) with e | hdx | hxd
    · exact (hn ((h.1.eq_of_same_members _ _ e).symm ▸ hf)).elim
    · exact (hn (restrict_fit h hb hx hk hdx hf)).elim
    · exact hxd
  · intro hxd
    obtain ⟨U,hu,i,hi,hinj⟩ := (hbase x hx).mpr hxd
    obtain ⟨V,hv⟩ := jh_value_exists_l hM b
    exact ⟨V,hv,i,jh_value_mono_l hM hle hu hv i hi,hinj⟩

theorem at_cut (h : M.Models ZF) (hd : M.IsOrdinal δ) (hk : M.mem κ δ)
    (hbase : ∀ x, M.IsOrdinal x → (Fits h κ x δ ↔ M.mem x δ))
    (ha : M.IsOrdinal a) (hc : Cut h κ δ a) :
    M.MemberSubset δ a ∧ ∀ x, M.IsOrdinal x → (Fits h κ x a ↔ M.mem x δ) := by
  let hKP := ZF.modelsKP h
  have hle : M.MemberSubset δ a := by
    rcases Structure.IsOrdinal.trichotomy h.1 hd ha (KP.difference_exists_d hKP)
      (KP.intersection_exists_d hKP δ a) with e | hda | had
    · exact fun x hx => (e x).mp hx
    · exact ha.transitive _ hda
    · exact (KP.mem_irrefl_d hKP δ ((hbase δ hd).mp ((hc δ hd).mpr had))).elim
  exact ⟨hle,stable h hd hk hbase ha (fun hf => KP.mem_irrefl_d hKP a ((hc a ha).mp hf)) hle⟩

def levels_m {n} (k t : Term n) : Formula 1 n :=
  .existsE <| .conj (fn0_m t.weaken t.weaken .newest) <| .forallE <| .forallE <|
    .imp (rd_entry0_m (.bound 1) .newest (.bound 2))
      (cut_m k.weaken.weaken.weaken (.bound 1) .newest)
derive_free_closed levels_m

def clubLevels_m {n} (k t : Term n) : Formula 1 n :=
  .existsE <| .conj (club_m .newest t.weaken) <| Formula.forallMem .newest <|
    .conj (.mem k.weaken.weaken .newest) <| .conj (cofinal_m .newest .newest) <|
      .forallE <| .imp (Formula.isOrdinal .newest) <|
        .iff (fits_m k.weaken.weaken.weaken .newest (.bound 1)) (.mem .newest (.bound 1))
derive_free_closed clubLevels_m

theorem levels_sat (h : M.Models ZF) {n} (ρ : Env M n) (k t : Term n) :
    Formula.satisfies ρ (levels_m k t) ↔ Levels h (k.eval ρ) (t.eval ρ) := by
  simp only [levels_m,Levels,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,fn0_sat_l h.1,rd_entry0_sat_l h.1,
    cut_sat h,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

theorem clubLevels_sat (h : M.Models ZF) {n} (ρ : Env M n) (k t : Term n) :
    Formula.satisfies ρ (clubLevels_m k t) ↔ ClubLevels h (k.eval ρ) (t.eval ρ) := by
  simp only [clubLevels_m,ClubLevels,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_isOrdinal_iff,Formula.satisfies_mem_iff,Formula.satisfies_forallMem_iff,
    club_sat,cofinal_sat,fits_sat h,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

def initial_m {n} (k d a : Term n) : Formula 1 n :=
  .forallE <| .imp (Formula.isOrdinal .newest) <|
    .iff (fits_m k.weaken .newest a.weaken) (.mem .newest d.weaken)
derive_free_closed initial_m

theorem initial_sat (h : M.Models ZF) {n} (ρ : Env M n) (k d a : Term n) :
    Formula.satisfies ρ (initial_m k d a) ↔
      ∀ x, M.IsOrdinal x → (Fits h (k.eval ρ) x (a.eval ρ) ↔ M.mem x (d.eval ρ)) := by
  simp only [initial_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_isOrdinal_iff,Formula.satisfies_iff_iff,fits_sat h,
    Formula.satisfies_mem_iff,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

def atCut_m {n} (k : Term n) : Formula 1 n :=
  .forallE <| .forallE <| .imp (Formula.isOrdinal (.bound 1)) <|
    .imp (.mem k.weaken.weaken (.bound 1)) <|
    .imp (initial_m k.weaken.weaken (.bound 1) (.bound 1)) <|
    .imp (Formula.isOrdinal .newest) <| .imp (cut_m k.weaken.weaken (.bound 1) .newest) <|
    .conj (Formula.subset (.bound 1) .newest) (initial_m k.weaken.weaken (.bound 1) .newest)
derive_free_closed atCut_m

theorem atCut_sat (h : M.Models ZF) {n} (ρ : Env M n) (k : Term n) :
    Formula.satisfies ρ (atCut_m k) := by
  simp only [atCut_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_isOrdinal_iff,Formula.satisfies_mem_iff,initial_sat h,cut_sat h,
    Formula.satisfies_conj_iff,Formula.satisfies_subset_iff]
  intro d a hd hk hbase ha hcut
  exact at_cut h hd hk hbase ha hcut

def collapse_m : Formula 1 0 :=
  .forallE <| .forallE <| .forallE <|
  .imp (Formula.isOmega (.bound 2)) <|
  .imp (Formula.isInfiniteCardinal kpair_convention_l (.bound 2) (.bound 1)) <|
  .imp (hartogs_m kpair_convention_l .newest (.bound 1)) <|
    .conj (levels_m (.bound 1) .newest) <|
      .conj (clubLevels_m (.bound 1) .newest) (atCut_m (.bound 1))
derive_free_closed collapse_m

def collapseSentence : Sentence := ⟨collapse_m,collapse_m_freeClosed⟩

theorem collapse_zfl (h : M.Models ZFL) : M.SatisfiesSentence collapseSentence := by
  have hz : M.Models ZF := ⟨h.1,fun s hs => h.2 s (.zf hs)⟩
  have hvl : M.SatisfiesSentence Axioms.vl_axiom := h.2 _ .constructible
  let I := kp_pair_l (ZF.modelsKP hz)
  let hc := js_zfc_l hz hvl
  rw [Structure.satisfiesSentence_iff]
  intro f
  have hall := (vl_sat_l (ZF.modelsKP hz) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp hvl f)
  change Formula.satisfies _ collapse_m
  simp only [collapse_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_isOmega_iff,Formula.satisfies_isInfiniteCardinal_iff I hz.1,
    hartogs_m,Formula.satisfies_conj_iff,Formula.satisfies_isOrdinal_iff,
    Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_cardinalLessOrEqual_iff I hz.1,
    levels_sat hz,clubLevels_sat hz]
  intro w k t hw hk ht
  exact ⟨levels hc hall hw hk ht,club_levels hc hall hw hk ht,atCut_sat hz _ _⟩

theorem collapse_derives : Derives ZFL collapseSentence :=
  of_models (.zf .extensionality) fun _ => collapse_zfl

theorem collapse_in_L_derives : Derives ZF (Thinning.inL collapseSentence) := by
  apply of_models .extensionality
  intro M hz
  let hM := ZF.models_kpi_l hz
  let N := l_model_l hM
  let f := fun _ : FreeVarId => Classical.choice N.nonempty
  have h := (Structure.satisfiesSentence_iff N collapseSentence).mp
    (collapse_zfl (l_model_zfl_l hz)) f
  have tr := (l_rel_sat_l hM collapse_m ⟨Fin.elim0,f⟩).mp h
  rw [Structure.satisfiesSentence_iff]
  intro g
  exact (Formula.closed_env_l (l_rel_m collapse_m) (l_rel_closed_l _ collapse_m_freeClosed)
    (funext fun i => Fin.elim0 i)).mp tr

end InfinitaryCombinatorics.Jensen.CollapseLevels
