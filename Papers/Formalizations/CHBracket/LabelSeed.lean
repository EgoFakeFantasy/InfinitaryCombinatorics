import Formalizations.CHBracket.LabelCells
import Formalizations.CHBracket.LiftedFiltration

/-!
# A single ground labeling for an entire family of cylinder tests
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

namespace Lifted
variable (T : Lifted S κ w) {i j p q r a b c : S.Domain}
open Cuts.Reflection Palette
variable {g s X Y L : S.Domain} {F A : T.M₀.X.Domain}
  {G : S.Domain → Prop}

theorem seed_cell (r : T.W.X.Domain) (p : T.W.single.Rep) :
    Cell_d (S := S) (T.A.j A).val κ (T.A.j r).val (T.A.j r).val (T.A.value p) ↔
      T.W.single.Big (fun i => Cell_d (S := T.M₀.X) A (T.W.single.val T.W.single.identity i) r r
        (T.W.single.val p i)) := by
  let P := T.W.single
  let a : Fin 5 → P.Rep := ![P.fixed A,P.identity,P.fixed r,P.fixed r,p]
  let ρ : Env T.A.X 5 := ⟨T.A.tag ∘ a,fun _ => T.A.tag p⟩
  let φ : Formula 1 5 := cell_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have b : φ.FreeClosed := cell_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  have t := (cell_sat_l T.W.zfc.1 (image_env_l T.A.forget ρ)
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((T.A.delta (cell_delta ..) ρ).symm.trans ((T.A.los φ b a ρ (fun _ => rfl)).trans
      (P.congr fun i _ => cell_sat_l T.W.base.1 (P.sample a i)
        (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))))
  change Cell_d (S := S) (T.A.j A).val (T.A.value P.identity) (T.A.j r).val
    (T.A.j r).val (T.A.value p) ↔ P.Big (fun i =>
      Cell_d (S := T.W.X) (P.val (P.fixed A) i) (P.val P.identity i)
        (P.val (P.fixed r) i) (P.val (P.fixed r) i) (P.val p i)) at t
  rw [T.A.seed] at t
  exact t.trans (P.congr fun i m => by rw [P.fixed_val _ m,P.fixed_val _ m])

theorem labels {Y} (m : S.mem Y T.A.U) :
    ∃ X : T.M₀.X.Domain, ∀ r p, S.mem r κ → S.mem p T.κ₁ →
      (Cell_d (S := S) (T.A.j X).val κ r r p ↔ Rd_entry_d r p Y) := by
  obtain ⟨f,rfl⟩ := T.A.covers m
  have K := T.W.base
  have sep : Sep_schema_d T.W.X := T.W.separation
  let F := f.graph
  obtain ⟨D,d⟩ := Cuts.Reflection.space K T.W.K T.W.K
  obtainₛ X, x := ⟪z ∈ D | ∃ i r p, box_sat_l(z,i,r,r,p) ∧
    ∃ y, Rd_entry_d(i,y,F) ∧ Rd_entry_d(r,p,y)⟫ via sep
  refine ⟨X,fun r p s a => ?_⟩
  obtain ⟨g,rfl⟩ := T.A.covers (T.A.image_down a)
  let j : T.W.X.Domain := ⟨_,T.W.small s⟩
  have h := T.seed_cell (A := X) j g
  have y := T.A.los_entry (T.W.single.fixed j) g f
  have e : T.A.value (T.W.single.fixed j) = r := T.A.fixes s
  have z : (T.A.j j).val = r := T.A.fixes s
  rw [z] at h
  rw [e] at y
  refine h.trans (Iff.trans ?_ y.symm)
  let P := T.W.single
  have l (i) (k : S.mem i κ) (b : S.mem (P.val g i).val κ) :
      Cell_d (S := T.W.X) X (P.val P.identity i) j j (P.val g i) ↔
        Rd_entry_d (P.val (P.fixed j) i) (P.val g i) (P.val f i) := by
    have u : T.W.X.mem (P.val P.identity i) T.W.K := by
      change S.mem (P.val P.identity i).val κ
      rwa [P.id_val k]
    rw [P.fixed_val _ k]
    refine (Cuts.Reflection.encoded K d (P := fun i r p => ∃ y, Rd_entry_d i y F ∧ Rd_entry_d r p y)
      x u s b).trans ?_
    constructor
    · rintro ⟨q,w,n⟩
      have t := P.read_at f w
      rw [P.id_val k] at t
      exact t.symm ▸ n
    intro w
    have v := P.eval_at f _ u
    rw [P.id_val k] at v
    exact ⟨_,v,w⟩
  have b := (T.A.below_iff g).mp a
  exact ⟨fun a => P.mono (P.both.mpr ⟨b,a⟩) (fun i h v => (l i h v.1).mp v.2),
    fun a => P.mono (P.both.mpr ⟨b,a⟩) (fun i h v => (l i h v.1).mpr v.2)⟩

end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
