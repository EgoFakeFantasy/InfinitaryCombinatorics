import CategoryPatterns

/-! Bounds for simultaneous entry into increasing finite lists of dense open sets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Entrance_d / entrance_m (w S R s p i l) in M using I :=
  ⟪∃ t ∈ S, Formula.satisfies_isFunctionFromTo_iff(t,l,w) ∧ entry_sat_l(i,t,R) ∧
    s ⊆ t ∧ ∀ v ∈ t, v ∈ s ∨ v ∈ p⟫

set_predicate Cost_d / cost_m (w S R J p n b) in M using I :=
  ⟪∀ s, entry_sat_l(n,s,J) → ∀ i ∈ n, ∃ l ∈ b, Entrance_d(w,S,R,s,p,i,l)⟫
end

/-- The budget at time n pays for all the first n requirements with
the scheduled initial word. No external enumeration of those rows is used. -/
theoremₛ cost (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (plan : Schedule pairs w S J) (ready : Ready_d M w S R p) (hn : M.mem n w) :
    ∃ b, M.mem b w ∧ Cost_d pairs w S R J p n b := by
  obtain_dep ⟨s,hs,ns⟩ := plan.1.2.2 n hn
  let ρ := (((((Definable.nilEnv w).push w).push S).push R).push s).push p
  let φ : BinarySchema 5 := {
    code := closedₛ entrance_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i l : φ.denote ρ i l ↔ Entrance_d pairs w S R s p i l :=
    readₛ entrance_sat_l pairs Z.1 ((ρ.push i).push l)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,ff,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨t,ht,ti,st,agree⟩ := ready s hs i hi
    obtain_dep ⟨l,hl,ft⟩ := (space t).mp ht
    exact ⟨l,hl,(rel i l).mpr ⟨t,ht,ft,ti,st,agree⟩⟩)
  obtain_dep ⟨b,hb,bound⟩ := ZF.omega_prefix_bound_l zf hw ff hn
  refine ⟨b,hb,fun u nu i hi => ?_⟩
  have eq := plan.1.1.2 n s u ns nu
  subst u
  obtain_dep ⟨l,il⟩ := (ff.2.1 i).mp ((hw.isOrdinal kp).transitive n hn i hi)
  exact ⟨l,bound i l (.inl hi) il,(rel i l).mp (law i l il)⟩

theoremₛ budgets (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (plan : Schedule pairs w S J) (ready : Ready_d M w S R p) :
    ∃ h, M.mem h N ∧ ∀ n b, Entry_d M n b h → Cost_d pairs w S R J p n b := by
  let ρ := (((((Definable.nilEnv w).push w).push S).push R).push J).push p
  let φ : BinarySchema 5 := {
    code := closedₛ cost_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n b : φ.denote ρ n b ↔ Cost_d pairs w S R J p n b :=
    readₛ cost_sat_l pairs Z.1 ((ρ.push n).push b)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨h,fh,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro n hn
    obtain_dep ⟨b,hb,cap⟩ := cost Z hw space.1 plan ready hn
    exact ⟨b,hb,(rel n b).mpr cap⟩)
  exact ⟨h,(space.2 h).mpr fh,fun n b nb => (rel n b).mp (law n b nb)⟩

/-- Any eventually larger budget turns cofinally many successful trials
into a visit to each of the original dense rows. -/
theoremₛ successful (hw : M.IsOmega w)
    (fh : M.IsSetFunctionFromTo pairs h w w) (fg : M.IsSetFunctionFromTo pairs g w w)
    (pay : ∀ n b, Entry_d M n b h → Cost_d pairs w S R J p n b)
    (le : LeStar M w h g) (often : ∀ k, M.mem k w → Trial_d M w J p g k x) :
    Meets_d M w S R x := by
  obtain_dep ⟨k,hk,after⟩ := le
  intro i hi
  obtain_dep ⟨m,hm,km,im⟩ := above_two Z hw hk hi
  obtain_dep ⟨n,hn,mn,s,b,ns,nb,hit⟩ := often m hm
  have tr := ((hw.isOrdinal kp).mem hn).transitive m mn
  obtain_dep ⟨a,na⟩ := (fh.2.1 n).mp hn
  obtain_dep ⟨l,la,t,ht,ft,it,st,agree⟩ := pay n a na s ns i (tr i im)
  have lb : M.mem l b := by
    rcases after n hn (tr k km) a b na nb with eq | ab
    · exact eq ▸ la
    exact ((hw.isOrdinal kp).mem (fg.output_mem_of_pairMember nb)).transitive a ab l la
  have sub := ((hw.isOrdinal kp).mem (fg.output_mem_of_pairMember nb)).transitive.memberSubset lb
  exact ⟨t,ht,it,follows_entrance Z ft st agree sub hit⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
