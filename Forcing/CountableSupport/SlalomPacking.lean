import SlalomTests

/-! Packing rows without assuming natural numbers of a ground model are externally standard. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

variable (M : Structure.{u}) in
private set_predicate Read_d / read_m (e F d y) in M :=
  ⟪∀ p j l t x, entry_sat_l(p,d,e) → kpair_sat_l(p,j,l) →
    entry_sat_l(j,t,F) → entry_sat_l(l,x,t) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

/-- Evaluate a matrix of k words of length k inside one word of length
r along an injection of the square. Unused entries may be arbitrary. -/
private theoremₛ matrix (pos : ∃ x, M.mem x m) (sq : Square_d pairs k r)
    (sp : M.IsFunctionSpace pairs X k m) (fn : M.IsSetFunctionFromTo pairs F k X) :
    ∃ v, M.IsSetFunctionFromTo pairs v r m ∧ ∀ j t l x, Entry_d M j t F →
      Entry_d M l x t → ∃ d, Entry_d M d x v := by
  obtain_dep ⟨P,prod,e,inj⟩ := sq
  let ρ := ((Definable.nilEnv k).push e).push F
  let φ : BinarySchema 2 := {
    code := closedₛ read_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel d y : φ.denote ρ d y ↔ Read_d M e F d y :=
    readₛ read_sat_l M Z.1 ((ρ.push d).push y)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨v,fv,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := r) (Y := m) (by
    intro d _
    by_cases used : ∃ p, Entry_d M p d e
    · obtain_dep ⟨p,pd⟩ := used
      obtain_dep ⟨j,hj,l,hl,jl⟩ := (prod p).mp (inj.1.input_mem_of_pairMember pd)
      obtain_dep ⟨t,ht,jt⟩ := fn.2.2 j hj
      obtain_dep ⟨x,hx,lx⟩ := ((sp t).mp ht).2.2 l hl
      refine ⟨x,hx,(rel d x).mpr ?_⟩
      intro q a b u y qd ab au by'
      have eq := inj.2 p q d pd qd
      subst q
      obtain ⟨rfl,rfl⟩ := pairs.injective jl ab
      have same := fn.1.2 j t u jt au
      subst u
      exact ((sp t).mp ht).1.2 l y x by' lx
    obtain_dep ⟨x,hx⟩ := pos
    exact ⟨x,hx,(rel d x).mpr fun p _ _ _ _ pd => (used ⟨p,pd⟩).elim⟩)
  refine ⟨v,fv,?_⟩
  intro j t l x jt lx
  obtain_dep ⟨p,jl⟩ := pairs.total j l
  have hp := (prod p).mpr ⟨j,fn.input_mem_of_pairMember jt,l,
    ((sp t).mp (fn.output_mem_of_pairMember jt)).input_mem_of_pairMember lx,jl⟩
  obtain_dep ⟨d,hd,pd⟩ := inj.1.2.2 p hp
  obtain_dep ⟨y,_,dy⟩ := fv.2.2 d hd
  exact ⟨d,((rel d y).mp (law d y dy) p j l t x pd jl jt lx).symm ▸ dy⟩

/-- The same packing argument handles the union of old predictors
and the decoding of a slalom of possible finite words. -/
theoremₛ pack (pos : ∃ x, M.mem x m) (sq : Square_d pairs k r)
    {n} (φ : BinarySchema n) (ρ : Env M n)
    (total : ∀ j, M.mem j k → ∃ t, M.IsSetFunctionFromTo pairs t k m ∧ φ.denote ρ j t)
    (hit : ∀ x, Entry_d M i x s → ∃ j, M.mem j k ∧ ∀ t,
      φ.denote ρ j t → ∃ l, Entry_d M l x t) :
    ∃ v, Lists_d pairs i s r m v := by
  obtainₛ X,sp := ⟪k ⟶ m⟫ using pairs
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := k) (Y := X) (by
    intro j hj
    obtain_dep ⟨t,ft,h⟩ := total j hj
    exact ⟨t,(sp t).mpr ft,h⟩)
  obtain_dep ⟨v,fv,cover⟩ := matrix Z pos sq sp fn
  refine ⟨v,fv,fun x ix => ?_⟩
  obtain_dep ⟨j,hj,any⟩ := hit x ix
  obtain_dep ⟨t,_,jt⟩ := fn.2.2 j hj
  obtain_dep ⟨l,lx⟩ := any t (law j t jt)
  exact cover j t l x jt lx

end Narrow

end InfinitaryCombinatorics.CountableSupport
