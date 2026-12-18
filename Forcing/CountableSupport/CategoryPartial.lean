import CategoryFresh

/-! Infinitely often equal prediction on arbitrary infinite domains. -/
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
open WidthCoding
section
variable (M : Structure.{u})

set_predicate OnSet_d / onSet_m (w A p d) in M :=
  ⟪∀ m ∈ w, ∃ t ∈ A, m ∈ t ∧ ∃ b ∈ w, entry_sat_l(t,b,p) ∧ entry_sat_l(t,b,d)⟫

set_predicate CopyOffer_d / copyOffer_m (w E q r t b) in M :=
  ⟪∀ n z, entry_sat_l(n,t,r) → entry_sat_l(n,z,q) →
    (∃ a ∈ w, proposal_sat_l(E,z,t,a)) → proposal_sat_l(E,z,t,b)⟫
end

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Offers_d / offers_m (w E A d g) in M using I :=
  ⟪∀ n z, entry_sat_l(n,z,g) → offer_sat_l(w,E,A,d,n,z)⟫

set_predicate Decode_d / decode_m (w E q p) in M using I :=
  ⟪∀ A d g, Offers_d(w,E,A,d,g) → Stem.matches_sat_l(w,q,g) → onSet_sat_l(w,A,p,d)⟫
end

/-- Encode any function on an arbitrary infinite set of coordinates. -/
theoremₛ offers (hw : M.IsOmega w) (code : Codes pairs w E)
    (inf : InfiniteReal_d M w A) (fd : M.IsSetFunctionFromTo pairs d w w) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Offers_d pairs w E A d g := by
  let ρ := ((((Definable.nilEnv w).push w).push E).push A).push d
  let φ : BinarySchema 4 := {
    code := closedₛ offer_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n z : φ.denote ρ n z ↔ Offer_d pairs w E A d n z :=
    readₛ offer_sat_l pairs Z.1 ((ρ.push n).push z)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro n hn
    obtain_dep ⟨z,hz,good⟩ := offer Z hw code inf fd hn
    exact ⟨z,hz,(rel n z).mpr good⟩)
  exact ⟨g,fn,fun n z nz => (rel n z).mp (law n z nz)⟩

theoremₛ copy_offers (fq : M.IsSetFunctionFromTo pairs q w w)
    (inj : M.IsSetInjectionFromTo pairs r w w) (E : M.Domain) :
    ∃ p, M.IsSetFunctionFromTo pairs p w w ∧
      ∀ t b, Entry_d M t b p → CopyOffer_d M w E q r t b := by
  let ρ := ((((Definable.nilEnv w).push w).push E).push q).push r
  let φ : BinarySchema 4 := {
    code := closedₛ copyOffer_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel t b : φ.denote ρ t b ↔ CopyOffer_d M w E q r t b :=
    readₛ copyOffer_sat_l M Z.1 ((ρ.push t).push b)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨p,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro t ht
    by_cases hit : ∃ n z, Entry_d M n t r ∧ Entry_d M n z q ∧
        ∃ a, M.mem a w ∧ Proposal_d M E z t a
    · obtain_dep ⟨n,z,nt,nz,b,hb,ok⟩ := hit
      refine ⟨b,hb,(rel t b).mpr ?_⟩
      intro i x it ix _
      have e := inj.2 i n t it nt
      subst i
      exact fq.1.2 n z x nz ix ▸ ok
    exact ⟨t,ht,(rel t t).mpr fun n z nt nz ex => (hit ⟨n,z,nt,nz,ex⟩).elim⟩)
  exact ⟨p,fn,fun t b tb => (rel t b).mp (law t b tb)⟩

/-- A single response to q is valid simultaneously for every partial
function whose encoding agrees with q cofinally often. -/
theoremₛ partial_matcher (hw : M.IsOmega w) (fq : M.IsSetFunctionFromTo pairs q w w)
    (E : M.Domain) :
    ∃ p, M.IsSetFunctionFromTo pairs p w w ∧ Decode_d pairs w E q p := by
  obtain_dep ⟨r,inj,choose⟩ := pick_coordinates Z hw fq E
  obtain_dep ⟨p,fp,copy⟩ := copy_offers Z fq inj E
  refine ⟨p,fp,?_⟩
  intro A d g enc hits m hm
  obtain_dep ⟨n,hn,mn,z,_,nz,ng⟩ := hits m hm
  obtain_dep ⟨t,ht,nt⟩ := inj.1.2.2 n hn
  have good := enc n z ng
  obtain ⟨lt,prop⟩ := choose n t z nt nz A d good
  obtain_dep ⟨b,hb,tb⟩ := fp.2.2 t ht
  obtain ⟨ha,td⟩ := good.2 t b (copy t b tb n z nt nz prop)
  exact ⟨t,ha,((hw.isOrdinal kp).mem ht).transitive n lt m mn,b,hb,tb,td⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
