import Formalizations.UniversalNull.SampleProduct

/-! Countable mixtures of two-valued states. A subset of an internal
finite ordinal votes according to its first missing bit. On all later
levels, component i gets at least one vote in every 2^(i+1). -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

open CantorMass
variable {N O : M.Domain}
section
variable (M : Structure.{u})
set_predicate Tail_d / tail_m (w W) in M :=
  ⟪∃ k ∈ w, ∀ m ∈ w, k ⊆ m → ∀ U, Formula.satisfies_isPowerSet_iff(U,m) → U ∈ W⟫
set_predicate Routing_d / routing_m (w F j V) in M :=
  ⟪(∃ i ∈ w, entry_sat_l(i,V,F)) ∧ ∀ i ∈ w, i ⊆ j → i ∉ j → entry_sat_l(i,V,F)⟫
end

theoremₛ cube_trials (hw : M.IsOmega w) (pj : M.IsPowerSetOf J w) :
    ∃ I L, Trials_d pairs w J I L ∧
      (∀ U, M.mem U I ↔ ∃ n, M.mem n w ∧ M.IsPowerSetOf U n) ∧
      ∀ W, M.mem W L ↔ M.MemberSubset W I ∧ Tail_d M w W := by
  obtainₛ Q,pow := ⟪𝒫(J)⟫
  obtainₛ I,cut := ⟪U ∈ Q | ∃ n ∈ w, Formula.satisfies_isPowerSet_iff(U,n)⟫
  have read U : M.mem U I ↔ ∃ n, M.mem n w ∧ M.IsPowerSetOf U n := by
    apply (cut U).trans
    refine ⟨And.right,fun h => ⟨(pow U).mpr ?_,h⟩⟩
    obtain_dep ⟨n,hn,pn⟩ := h
    exact fun j h => (pj j).mpr fun x hx => (hw.isOrdinal kp).transitive n hn x ((pn j).mp h x hx)
  obtainₛ P,all := ⟪𝒫(I)⟫
  obtainₛ L,base := ⟪W ∈ P | tail_sat_l(w,W)⟫
  have filt W := (base W).trans (and_congr (all W) Iff.rfl)
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  refine ⟨I,L,⟨?_,⟨fun W h => ((filt W).mp h).1,?_,?_,?_⟩,?_⟩,read,filt⟩
  · intro U hu
    obtain_dep ⟨n,hn,pn⟩ := (read U).mp hu
    exact ⟨(pow U).mp ((cut U).mp hu).1,small_words Z hw hn pn,n,(pn n).mpr (fun _ h => h)⟩
  · exact (filt I).mpr ⟨fun _ h => h,o,ho,fun m hm _ U u => (read U).mpr ⟨m,hm,u⟩⟩
  · intro X Y xl xy yi
    obtain_dep ⟨_,k,hk,late⟩ := (filt X).mp xl
    exact (filt Y).mpr ⟨yi,k,hk,fun m hm km U u => xy U (late m hm km U u)⟩
  · intro X Y xl yl
    obtain_dep ⟨xi,k,hk,first⟩ := (filt X).mp xl
    obtain_dep ⟨_,l,hl,second⟩ := (filt Y).mp yl
    obtain_dep ⟨n,hn,kn,ln⟩ := join_nat Z hw hk hl
    obtainₛ H,meet := ⟪x ∈ X | x ∈ Y⟫
    exact ⟨H,(filt H).mpr ⟨fun x h => xi x ((meet x).mp h).1,n,hn,
      fun m hm nm U u => (meet U).mpr ⟨first m hm (fun x h => nm x (kn x h)) U u,
        second m hm (fun x h => nm x (ln x h)) U u⟩⟩,
        fun x h => ((meet x).mp h).1,fun x h => ((meet x).mp h).2⟩
  intro W wl
  obtain_dep ⟨_,k,hk,late⟩ := (filt W).mp wl
  obtainₛ U,u := ⟪𝒫(k)⟫
  exact ⟨U,late k hk (fun _ h => h) U u⟩

theoremₛ routing (hw : M.IsOmega w) (panel : Panel_d pairs A R z w F) (J : M.Domain) :
    ∃ G, Panel_d pairs A R z J G ∧ ∀ i, M.mem i w → ∀ j, M.mem j J →
      M.MemberSubset i j → ¬ M.mem i j → ∀ x, Vote_d M F x i → Vote_d M G x j := by
  obtain_dep ⟨Q,pow,ff,states⟩ := panel
  let η := ((Definable.nilEnv w).push w).push F
  let φ : BinarySchema 2 := {
    code := closedₛ routing_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read j V : φ.denote η j V ↔ Routing_d M w F j V :=
    readₛ routing_sat_l M Z.1 ((η.push j).push V) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := J) (Y := Q) (by
    intro j _
    by_cases has : ∃ i, M.mem i w ∧ M.MemberSubset i j ∧ ¬ M.mem i j
    · obtain_dep ⟨i,hi,ij,no⟩ := has
      obtain_dep ⟨V,hv,iv⟩ := ff.2.2 i hi
      refine ⟨V,hv,(read j V).mpr ⟨⟨i,hi,iv⟩,?_⟩⟩
      intro l hl lj miss
      rcases (hw.isOrdinal kp).compare_eq_l Z.1 hi hl with rfl | h | h
      · exact iv
      · exact (no (lj i h)).elim
      exact (miss (ij l h)).elim
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    obtain_dep ⟨V,hv,ov⟩ := ff.2.2 o ho
    exact ⟨V,hv,(read j V).mpr ⟨⟨o,ho,ov⟩,fun i hi ij no => (has ⟨i,hi,ij,no⟩).elim⟩⟩)
  refine ⟨G,⟨Q,pow,fg,?_⟩,?_⟩
  · intro j V jv
    obtain_dep ⟨i,_,iv⟩ := ((read j V).mp (law j V jv)).1
    exact states i V iv
  rintro i hi j hj ij no x ⟨U,iu,xu⟩
  obtain_dep ⟨V,_,jv⟩ := fg.2.2 j hj
  have iv := ((read j V).mp (law j V jv)).2 i hi ij no
  exact ⟨V,jv,(ff.1.2 i U V iu iv) ▸ xu⟩

/-- Overwrite the first k bits by i. The original prefix and the
resulting voter recover every word of length m, giving the bound. -/
theoremₛ cylinder_frequency (hw : M.IsOmega w) (pj : M.IsPowerSetOf J w)
    (levels : ∀ U, M.mem U I ↔ ∃ n, M.mem n w ∧ M.IsPowerSetOf U n)
    (filt : ∀ W, M.mem W L ↔ M.MemberSubset W I ∧ Tail_d M w W)
    (hi : M.mem i w)
    (yes : ∀ j, M.mem j J → M.MemberSubset i j → ¬ M.mem i j → Vote_d M G x j) :
    ∃ n, M.mem n w ∧ Frequent_d pairs L G n x := by
  obtain_dep ⟨k,sk,hk⟩ := hw.1.2 i hi
  have ik := sk.predecessor_mem
  have sub := ((hw.isOrdinal kp).mem hk).transitive.memberSubset ik
  obtainₛ D,pd := ⟪𝒫(k)⟫
  obtain_dep ⟨n,hn,dn⟩ := small_words Z hw hk pd
  obtainₛ W,cut := ⟪U ∈ I | enough_sat_l(G,n,x,U)⟫ using pairs
  refine ⟨n,hn,W,(filt W).mpr ⟨fun U h => ((cut U).mp h).1,k,hk,?_⟩,
    fun U h => ((cut U).mp h).2⟩
  intro m hm km U pu
  refine (cut U).mpr ⟨(levels U).mpr ⟨m,hm,pu⟩,?_⟩
  intro Y part
  obtainₛ A,da := ⟪D × Y⟫ using pairs
  obtainₛ B,nb := ⟪n × Y⟫ using pairs
  refine ⟨B,nb,CantorMass.trans Z ?_ (CantorMass.product Z da nb dn (CantorMass.refl Z Y))⟩
  apply restore_bits Z da (D := k)
  intro a ha
  obtain_dep ⟨t,b,tk,_,_,rebuild⟩ := decompose Z k a
  obtain_dep ⟨j,patch'⟩ := patch Z k i a
  have jm := patch_sub patch' (fun l h => km l (sub l h)) ((pu a).mp ha)
  have hj := (pj j).mpr fun l h => (hw.isOrdinal kp).transitive m hm l (jm l h)
  have hit := yes j hj (fun l h => (patch' l).mpr (.inl h))
    (fun ij => KP.mem_irrefl_d kp i ((patch_on patch' i ik).mpr ij))
  refine ⟨t,j,(pd t).mpr tk,(part j).mpr ⟨(pu j).mpr jm,hit⟩,?_⟩
  intro l
  by_cases lk : M.mem l k
  · exact (patch_on rebuild l lk).symm.trans
      ⟨Or.inl,fun h => h.elim id (fun h => (h.2 lk).elim)⟩
  exact ⟨fun h => .inr ⟨(patch_off patch' sub lk).mp h,lk⟩,fun h =>
    h.elim (fun lt => (lk (tk l lt)).elim) (fun e => (patch_off patch' sub lk).mpr e.1)⟩

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Mixture_d / mixture_m () bound in M using K₀ :=
  ⟪∀ w A R z F, Formula.satisfies_isOmega_iff(w) → algebra_sat_l(A,R,z) →
    panel_sat_l(A,R,z,w,F) →
    (∀ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) → ∃ i ∈ w, vote_sat_l(F,x,i)) →
    ∃ J I L G, Formula.satisfies_isPowerSet_iff(J,w) ∧ trials_sat_l(w,J,I,L) ∧
      panel_sat_l(A,R,z,J,G) ∧
      (∀ i ∈ w, ∀ j ∈ J, i ⊆ j → i ∉ j → ∀ x, vote_sat_l(F,x,i) → vote_sat_l(G,x,j)) ∧
      positive_sat_l(w,A,z,L,G) ∧
      ∀ X, disjoint_sat_l(A,R,z,X) → Formula.satisfies_cardinalLessOrEqual_iff(X,w)⟫
end

theoremₛ mixture_in_model : Mixture_d pairs := by
  intro w A R z F hw alg panel hits
  obtainₛ J,pj := ⟪𝒫(w)⟫
  obtain_dep ⟨I,L,trials,levels,filt⟩ := cube_trials Z hw pj
  obtain_dep ⟨G,pg,send⟩ := routing Z hw panel J
  have pos : Positive_d pairs w A z L G := by
    intro x hx ne
    obtain_dep ⟨i,hi,vote⟩ := hits x hx ne
    exact cylinder_frequency Z hw pj levels filt hi (fun j hj ij no => send i hi j hj ij no x vote)
  exact ⟨J,I,L,G,pj,trials,pg,send,pos,chain_in_model Z w A R z J I L G hw alg pg trials pos⟩

def mixture : Sentence := ⟨mixture_m,mixture_m_freeClosed⟩

theoremₛ derives_mixture : Derives ZFC mixture := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (mixture_sat_l I₀ z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (mixture_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
