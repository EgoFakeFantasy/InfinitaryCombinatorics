import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Combinatorics.Mildenberger
import SplittingUpper

/-! An escape for every pair of functions from a small family. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Groupwise
open YesMetaZFC.SetTheory.Combinatorics

variable {w k P B X Y f g i j n m a b z s t D F H A L E R Q U V N d γ α β T v x y u c e r h l μ δ C : M.Domain}

section
variable (M : Structure.{u})

/-- A common strict pointwise upper bound. -/
set_predicate Higher_d / higher_m (f h u) in M :=
  ⟪∀ i a b c, entry_sat_l(i,a,f) → entry_sat_l(i,b,h) →
    entry_sat_l(i,c,u) → a ∈ c ∧ b ∈ c⟫

private set_predicate Top_d / top_m (f h i c) in M :=
  ⟪∀ a b, entry_sat_l(i,a,f) → entry_sat_l(i,b,h) → a ∈ c ∧ b ∈ c⟫

private set_predicate PairTop_d / pairTop_m (v u) in M :=
  ⟪∀ f h, kpair_sat_l(v,f,h) → higher_sat_l(f,h,u)⟫

end

private theoremₛ upper (hw : M.IsOmega w) (ff : M.IsSetFunctionFromTo pairs f w w)
    (fh : M.IsSetFunctionFromTo pairs h w w) :
    ∃ u, M.IsSetFunctionFromTo pairs u w w ∧ Higher_d M f h u := by
  let ρ := ((Definable.nilEnv w).push f).push h
  let φ : BinarySchema 2 := {
    code := closedₛ top_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i c : φ.denote ρ i c ↔ Top_d M f h i c :=
    readₛ top_sat_l M Z.1 ((ρ.push i).push c)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨u,fu,read⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨x,hx,ix⟩ := ff.2.2 i hi
    obtain_dep ⟨y,hy,iy⟩ := fh.2.2 i hi
    obtain_dep ⟨c,hc,xc,yc⟩ := above_two Z hw hx hy
    exact ⟨c,hc,(rel i c).mpr (fun a b ia ib => ⟨ff.1.2 i x a ix ia ▸ xc,
      fh.1.2 i y b iy ib ▸ yc⟩)⟩)
  exact ⟨u,fu,fun i a b c ia ib ic => (rel i c).mp (read i c ic) a b ia ib⟩

/-- A family of size below 𝔡 has a common escape even against
the pointwise maximum of any two of its members. -/
theoremₛ pair_escape (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs N w w)
    (dc : M.IsCardinal pairs d) (hd : Ev_d_d pairs w N d)
    (sub : M.MemberSubset B N) (lt : M.mem α d) (cap : M.CardinalLessOrEqual pairs B α) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ ∀ f h, M.mem f B → M.mem h B →
      ∃ u, M.IsSetFunctionFromTo pairs u w w ∧ Higher_d M f h u ∧ ¬ Ev_le_d pairs w g u := by
  obtain_dep ⟨μ,md,inf,⟨j,hj⟩,_⟩ := ZF.common_cardinal_l pairs zf dc.1
    (ev_d_gt_omega_l pairs zf hw space dc hd) lt lt
  obtain_dep ⟨i,hi⟩ := cap
  have small := ZF.exists_compositionInjection zf pairs hi hj
  obtainₛ W,prod := ⟪B × B⟫ using pairs
  have size := ZF.infinite_product_l pairs zf hw inf small small prod
  let ρ := Definable.nilEnv w
  let φ : BinarySchema 0 := { code := closedₛ pairTop_m (.bound 1) .newest }
  have rel v u : φ.denote ρ v u ↔ PairTop_d M v u :=
    readₛ pairTop_sat_l M Z.1 ((ρ.push v).push u) (.bound 1) .newest
  obtain_dep ⟨R,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := W) (Y := N) (by
    intro v hv
    obtain_dep ⟨f,hf,h,hh,p⟩ := (prod v).mp hv
    obtain_dep ⟨u,fu,up⟩ := upper Z hw ((space f).mp (sub f hf)) ((space h).mp (sub h hh))
    refine ⟨u,(space u).mpr fu,(rel v u).mpr ?_⟩
    intro a b q
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p q
    exact up)
  obtainₛ T,ran := ⟪ranₛ(R)⟫
  have le := small_range Z inf.1.1 size fn.1 fn.2.1 ran
  have tn : M.MemberSubset T N := fun u hu =>
    ((ran u).mp hu).elim fun _ e => fn.output_mem_of_pairMember e
  obtain_dep ⟨g,hg,out⟩ := ev_not_dominating_l pairs hd md tn le
  refine ⟨g,(space g).mp hg,fun f h hf hh => ?_⟩
  obtain_dep ⟨v,p⟩ := (pairs).total f h
  obtain_dep ⟨u,hu,vu⟩ := fn.2.2 v ((prod v).mpr ⟨f,hf,h,hh,p⟩)
  exact ⟨u,(space u).mp hu,(rel v u).mp (law v u vu) f h p,out u ((ran u).mpr ⟨v,vu⟩)⟩

end Characteristics.Groupwise
end InfinitaryCombinatorics.CountableSupport
