import Formalizations.CHBracket.CutAbsolute
import Formalizations.CHBracket.CutFactors

/-!
# The second ultrapower supplies the opens in the backwards computation

Use Separation there for the bounded tests on the original ordinal
tables. The projection index is the corresponding σ-image.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}

theorem System.cone_value (P : System S J) (h : P.Has p) {U}
    (t : ∀ x, S.mem x U ↔ P.Has x ∧ ConeAt_d (S := S) P.B P.R p x) :
    P.Value p U := by
  have Z := P.zf
  let B := P.B
  let R := P.R
  obtainₛ A, a := ⟪y ∈ B | rd_entry0_sat_l(y,p,R)⟫
  have g : P.Hull A U := by
    intro x
    refine (t x).trans (and_congr_right (fun _ => ?_))
    constructor
    · intro c y k l
      obtain ⟨z,m,b,e⟩ := c y k l
      exact ⟨z,(a z).mpr ⟨m,e⟩,b⟩
    intro c y k l
    obtain ⟨z,m,b⟩ := c y k l
    exact ⟨z,((a z).mp m).1,b,((a z).mp m).2⟩
  refine ⟨P.open_hull (fun _ m => ((a _).mp m).1) g,
    (t _).mpr ⟨h,fun y k l => ⟨y,k,P.refl k,l⟩⟩,fun V v l => P.hull_least v ?_ g⟩
  exact fun _ m => v.2.1 _ l _ ((a _).mp m).1 ((a _).mp m).2

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem cone_in (P : System S J) (b : S.mem P.B M.U) (r : S.mem P.R M.U) (h : P.Has p) :
    ∃ V, S.mem V M.U ∧ P.Value p V := by
  let B : M.X.Domain := ⟨_,b⟩
  let R : M.X.Domain := ⟨_,r⟩
  let a : M.X.Domain := ⟨_,M.down b h⟩
  have sep : Sep_schema_d M.X := M.separation
  have ext := M.ext
  obtainₛ V, v := ⟪x ∈ B | coneAt_sat_l(B,R,a,x)⟫ via sep
  refine ⟨V.val,V.property,P.cone_value h (M.separated (B := B) (V := V)
    (f := fun x => ConeAt_d (S := S) P.B P.R p x) ?_)⟩
  exact fun x => (v x).trans (and_congr_right (fun _ => M.cone B R a x))

theorem pr_in (k B R L i U : M.X.Domain) : ∃ V, S.mem V M.U ∧
    ∀ p, S.mem p V ↔ S.mem p B.val ∧
      ProjectAt_d (S := S) k.val B.val R.val L.val i.val U.val p := by
  have sep : Sep_schema_d M.X := M.separation
  have ext := M.ext
  obtainₛ V, v := ⟪x ∈ B | projectAt_sat_l(k,B,R,L,i,U,x)⟫ via sep
  refine ⟨V.val,V.property,M.separated (B := B) (V := V)
    (f := fun x => ProjectAt_d (S := S) k.val B.val R.val L.val i.val U.val x) ?_⟩
  exact fun x => (v x).trans (and_congr_right (fun _ => M.projection k B R L i U x))

end TransitiveModel

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables)

theorem target_closed : C.target.Closed T.D.U := by
  have b := (T.D.j T.B).property
  have r := (T.D.j T.R).property
  refine ⟨b,fun _ _ u v => T.M₂.inter u v,fun _ h => T.M₂.cone_in C.target b r h,?_⟩
  intro i k U h
  let a := T.right.map ⟨i,T.inside ((C.scope _).mp k).2⟩
  have eq : a.val = T.σ i := T.σ_val _
  obtain ⟨V,m,t⟩ := T.M₂.pr_in (T.D.j T.W.K) (T.D.j T.B) (T.D.j T.R) (T.D.j T.L) a ⟨_,h⟩
  rw [eq] at t
  refine ⟨V,m,fun _ y => ((t _).mp y).1,fun x y => ?_⟩
  refine (t x).trans ((and_iff_right y).trans ?_)
  exact ⟨fun g _ u e _ l z => g _ u e _ l ((C.cut₂ k).mp z),
    fun g _ u e _ l z => g _ u e _ l ((C.cut₂ k).mpr z)⟩

end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
