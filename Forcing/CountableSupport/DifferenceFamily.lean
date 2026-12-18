import LocalCountable
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace

/-! A continuum-sized eventually different family in every ZFC model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open YesMetaZFC.SetTheory.Combinatorics
variable {w h k A J E L i j f g s B X Y v R P N m t F H c a b D : M.Domain}

/-- A family of functions on ω such that any two distinct members
are eventually different, with all thresholds internal to M. -/
def EDFamily (I : kpair_convention_l.Interpretation M) (w F : M.Domain) : Prop :=
  (∀ f, M.mem f F → M.IsSetFunctionFromTo I f w w) ∧
    ∀ f g, M.mem f F → M.mem g F → Stem.Matches_d M w f g → f = g

section
variable (M : Structure.{u})
private set_predicate CodeSet_d / codeSet_m (E X i n) in M :=
  ⟪∃ u, entry_sat_l(u,n,E) ∧ ∀ j, j ∈ u ↔ j ∈ X ∧ j ∈ i⟫

private set_predicate EncodeSet_d / encodeSet_m (E X f) in M :=
  ⟪∀ i n, entry_sat_l(i,n,f) → CodeSet_d(E,X,i,n)⟫
end

private theoremₛ encode_set (hw : M.IsOmega w)
    (space : ∀ u, M.mem u D ↔ M.MemberSubset u w ∧ Finite_d pairs w u)
    (inj : M.IsSetInjectionFromTo pairs E D w) (X : M.Domain) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧ EncodeSet_d M E X f := by
  let ρ := ((Definable.nilEnv w).push E).push X
  let φ : BinarySchema 2 := {
    code := closedₛ codeSet_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i n : φ.denote ρ i n ↔ CodeSet_d M E X i n :=
    readₛ codeSet_sat_l M Z.1 ((ρ.push i).push n)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,ff,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtainₛ u, test := ⟪j ∈ X | j ∈ i⟫
    have sub : M.MemberSubset u i := fun j hj => ((test j).mp hj).2
    have small : Finite_d pairs w u := ⟨i,hi,ZF.exists_inclusionInjection zf pairs sub⟩
    have uw : M.MemberSubset u w := fun j hj => (hw.isOrdinal kp).transitive i hi j (sub j hj)
    obtain_dep ⟨n,hn,un⟩ := inj.1.2.2 u ((space u).mpr ⟨uw,small⟩)
    exact ⟨n,hn,(rel i n).mpr ⟨u,un,test⟩⟩)
  exact ⟨f,ff,fun i n pair => (rel i n).mp (law i n pair)⟩

private theoremₛ recover_set (inj : M.IsSetInjectionFromTo pairs E D w)
    (xw : M.MemberSubset X w) (yw : M.MemberSubset Y w)
    (ex : EncodeSet_d M E X f) (ey : EncodeSet_d M E Y g)
    (hit : Stem.Matches_d M w f g) : X = Y := by
  apply Z.1.eq_of_same_members
  intro j
  by_cases hj : M.mem j w
  · obtain_dep ⟨i,_,ji,n,_,e1,e2⟩ := hit j hj
    obtain_dep ⟨u,un,ux⟩ := ex i n e1
    obtain_dep ⟨v,vn,vy⟩ := ey i n e2
    have eq := inj.2 u v n un vn
    subst v
    exact ⟨fun h => ((vy j).mp ((ux j).mpr ⟨h,ji⟩)).1,
      fun h => ((ux j).mp ((vy j).mpr ⟨h,ji⟩)).1⟩
  exact iff_of_false (fun h => hj (xw j h)) (fun h => hj (yw j h))

/-- Code X by the sequence of codes for X ∩ i. Infinitely many
equal codes recover every bit. This gives a continuum-sized family
without having to choose a well-order of the reals. -/
theoremₛ difference_family (hw : M.IsOmega w) (power : M.IsPowerSetOf P w) :
    ∃ F, EDFamily pairs w F ∧ M.CardinalLessOrEqual pairs P F := by
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨D,space,E,inj⟩ := ZF.finite_family_space_l pairs zf hw
    ⟨ZF.omega_cardinal_l pairs zf hw,refl⟩ refl
  obtainₛ N, funs := ⟪w ⟶ w⟫ using pairs
  let ρ := (Definable.nilEnv w).push E
  let φ : BinarySchema 1 := {
    code := closedₛ encodeSet_m (.bound 2) (.bound 1) .newest }
  have rel X f : φ.denote ρ X f ↔ EncodeSet_d M E X f :=
    readₛ encodeSet_sat_l M Z.1 ((ρ.push X).push f)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H,fh,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := P) (Y := N) (by
    intro X _
    obtain_dep ⟨f,ff,enc⟩ := encode_set Z hw space inj X
    exact ⟨f,(funs f).mpr ff,(rel X f).mpr enc⟩)
  obtainₛ F, ran := ⟪ranₛ(H)⟫
  have sub f (hf : M.mem f F) := (funs f).mp
    (((ran f).mp hf).elim fun _ h => fh.output_mem_of_pairMember h)
  have eq X Y f g (xf : Entry_d M X f H) (yg : Entry_d M Y g H) :=
    recover_set Z inj ((power X).mp (fh.input_mem_of_pairMember xf))
      ((power Y).mp (fh.input_mem_of_pairMember yg))
      ((rel X f).mp (law X f xf)) ((rel Y g).mp (law Y g yg))
  refine ⟨F,⟨sub,?_⟩,H,⟨fh.1,fh.2.1,?_⟩,?_⟩
  · intro f g hf hg hit
    obtain_dep ⟨X,xf⟩ := (ran f).mp hf
    obtain_dep ⟨Y,yg⟩ := (ran g).mp hg
    exact fh.1.2 X f g xf ((eq X Y f g xf yg hit).symm ▸ yg)
  · intro X hx
    obtain_dep ⟨f,_,xf⟩ := fh.2.2 X hx
    exact ⟨f,(ran f).mpr ⟨X,xf⟩,xf⟩
  intro X Y f xf yf
  apply eq X Y f f xf yf
  intro n hn
  obtain_dep ⟨i,si,hi⟩ := hw.1.2 n hn
  obtain_dep ⟨x,hx,ix⟩ := (sub f ((ran f).mpr ⟨X,xf⟩)).2.2 i hi
  exact ⟨i,hi,si.predecessor_mem,x,hx,ix,ix⟩

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
