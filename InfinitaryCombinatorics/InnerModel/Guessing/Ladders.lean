import InfinitaryCombinatorics.InnerModel.Guessing.Enumeration

/-! # Stationary almost disjoint ladders refute G

The only arithmetic input is that the power set of the internal ω is
smaller than μ. For each countable test, the ladders it hits inject
into the power set of the test by taking their infinite traces.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate SmallContinuum / smallContinuum_m (w μ) in M using I :=
  ⟪∃ P, Formula.satisfies_isPowerSet_iff(P,w) ∧ Below(P,μ)⟫

set_predicate Mark / mark_m (w A T γ U) in M using I :=
  ⟪∃ X, Formula.satisfies_orderedPairMem_iff(γ,X,A) ∧
    (∀ z, z ∈ U ↔ z ∈ T ∧ z ∈ X) ∧ Formula.satisfies_equinumerous_iff(U,w)⟫

set_predicate SupportBound / supportBound_m (w D A i b) in M using I :=
  ⟪∀ T, Formula.satisfies_orderedPairMem_iff(i,T,D) →
    ∀ γ X, Formula.satisfies_orderedPairMem_iff(γ,X,A) → Hit(w,T,X) → γ ∈ b⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w ν μ S A T : M.Domain}

theoremₛ support_bound (hw : M.IsOmega w) (reg : M.IsRegularCardinal I μ)
    (cont : SmallContinuum I w μ) (ad : LadderSystem I w ν μ S A)
    (count : M.Equinumerous I T w) :
    ∃ b, M.mem b μ ∧ ∀ γ X, M.PairMember I γ X A → Hit I w T X → M.mem γ b := by
  obtain_dep ⟨P,pow,a,am,size⟩ := cont
  obtain_dep ⟨_,fn⟩ := ad.2.1
  obtainₛ Q, power := ⟪𝒫(T)⟫ via Z
  obtain_dep ⟨_,bij⟩ := count
  have qp := ZF.power_injection_l I Z power pow bij.1
  obtainₛ H, cut := ⟪γ ∈ S | ∃ U, Mark(w,A,T,γ,U)⟫ via Z using I
  have hm : M.MemberSubset H μ := fun γ h => ad.1.1 γ ((cut γ).mp h).1
  let φ : BinarySchema 3 :=
    ⟨closedₛ mark_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let env : Env M 3 := ⟨Fin.cases w (Fin.cases A (fun _ => T)),fun _ => w⟩
  have read γ U : φ.denote env γ U ↔ Mark I w A T γ U := readₛ mark_sat_l I Z.1 ..
  have hq : M.CardinalLessOrEqual I H Q := by
    refine code_bound C φ env read (fun γ h => ((cut γ).mp h).2) ?_ ?_
    · rintro γ U ⟨X,_,cap,_⟩
      exact (power U).mpr (fun z m => ((cap z).mp m).1)
    rintro γ δ U ⟨X,gx,cx,eq⟩ ⟨Y,dy,cy,_⟩
    apply Classical.byContradiction
    intro ne
    exact thin_excludes C hw (ad.2.2.2 γ X δ Y gx dy ne)
      (fun z m => ((cx z).mp m).2) (fun z m => ((cy z).mp m).2) (equi_le C (eq.symm Z I))
  obtain_dep ⟨b,bm,hb⟩ := strict_bound C reg hm ⟨a,am,transLE C hq (transLE C qp size)⟩
  refine ⟨b,bm,?_⟩
  rintro γ X gx ⟨U,cap,eq⟩
  exact hb γ ((cut γ).mpr ⟨fn.input_mem_of_pairMember gx,U,X,gx,cap,eq⟩)

theoremₛ ladders_not_g (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) (cont : SmallContinuum I w μ)
    (ladders : ObjectLadders I w ν μ) : ¬ ObjectG I w ν μ := by
  obtain_dep ⟨S,A,ad⟩ := ladders
  obtain_dep ⟨_,fn⟩ := ad.2.1
  rintro ⟨D,E,seq,club,guess⟩
  obtain_dep ⟨_,dn⟩ := seq.1
  let φ : BinarySchema 3 :=
    ⟨closedₛ supportBound_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let env : Env M 3 := ⟨Fin.cases w (Fin.cases D (fun _ => A)),fun _ => w⟩
  have read i b : φ.denote env i b ↔ SupportBound I w D A i b :=
    readₛ supportBound_sat_l I Z.1 ..
  obtain_dep ⟨B,cl,close⟩ := closure_for C hw wm reg φ env read (by
    intro i im
    obtain_dep ⟨T,_,it⟩ := dn.2.2 i im
    obtain_dep ⟨b,bm,hb⟩ := support_bound C hw reg cont ad (seq.2 i T it).2
    refine ⟨b,bm,?_⟩
    intro U iu γ X gx hit
    exact hb γ X gx ((dn.1.2 i U T iu it) ▸ hit))
  obtain_dep ⟨K,hk,cut⟩ := oc_inter_club_l I Z hw wm reg club cl
  obtain_dep ⟨γ,gs,gk⟩ := ad.1.2 K hk
  obtain ⟨ge,gb⟩ := (cut γ).mp gk
  obtain_dep ⟨X,_,gx⟩ := fn.2.2 γ gs
  obtain ⟨cof,test⟩ := ad.2.2.1 γ X gx
  obtain_dep ⟨i,ig,T,it,hit⟩ := guess γ ge cof X test
  obtain ⟨lim,all⟩ := close γ gb
  obtain_dep ⟨b,bg,hb⟩ := all i ig
  exact KP.mem_irrefl_d k γ (lim.1.transitive b bg γ (hb T it γ X gx hit))

theoremₛ ladders_not_pr (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) (cont : SmallContinuum I w μ)
    (ladders : ObjectLadders I w ν μ) : ¬ LocalPr I w μ ν :=
  fun pr => ladders_not_g C hw wm reg cont ladders (g_of_pr C hw wm reg pr)

end InfinitaryCombinatorics.DoddJensen.Guessing
