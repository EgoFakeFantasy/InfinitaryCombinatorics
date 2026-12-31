import Formalizations.CHBracket.ColorSmall
import Formalizations.CHBracket.ColorAbsolute

/-!
# The two images of a table

The second table is both the k-image and the σ-image of the first.
The two distinguished vertices of the second table are κ and κ₁.
All internal subsets of the palette occur in the source and are fixed.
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
variable {i j p q r a b : S.Domain}
open Palette
variable {d E : S.Domain}

structure Paint (T : Lifted S κ w) (d : S.Domain) where
  hd : S.mem d w
  A : T.M₀.X.Domain
  valid : Valid_d (S := S) κ d T.ground.B T.ground.R A.val

namespace Paint
variable {T : Lifted S κ w} (c : T.Paint d)
include c

abbrev first := (T.A.j c.A).val
abbrev second := (T.D.j c.A).val

theorem dk : S.mem d κ := T.W.ord.transitive _ T.wk _ c.hd

theorem finite : Finite_d (pairing T.W.zfc) w d :=
  ⟨d,c.hd,ZF.exists_inclusionInjection T.W.zf (pairing T.W.zfc) (fun _ h => h)⟩

theorem subset (s : S.MemberSubset E d) : S.mem E T.W.U :=
  T.M₀.finite T.hw (ZF.finite_subset_l (pairing T.W.zfc) T.W.zf c.finite s)
    (fun _ h => T.W.small (T.W.ord.transitive _ c.dk _ (s _ h)))

abbrev param (s : S.MemberSubset E d) : T.M₀.X.Domain := ⟨_,c.subset s⟩

theorem param₁ (s : S.MemberSubset E d) : (T.A.j (c.param s)).val = E :=
  T.j₁.fixed_subset (d := ⟨_,T.W.small c.dk⟩) T.fix₁ c.dk T.W.ord s

theorem param₂ (s : S.MemberSubset E d) : (T.D.j (c.param s)).val = E :=
  T.j₂.fixed_subset (d := ⟨_,T.W.small c.dk⟩) (k := T.W.K)
    (fun _ m => T.A.double_fixes T.D m) c.dk T.W.ord s

theorem valid₁ : Valid_d (S := S) T.κ₁ d T.first.B T.first.R c.first := by
  have g := (T.j₁.valid T.W.K ⟨_,T.W.small c.dk⟩ T.B T.R c.A).mp c.valid
  have eq : (T.j₁.map ⟨_,T.W.small c.dk⟩).val = d := T.A.fixes c.dk
  rw [eq] at g
  exact g

theorem valid₂ : Valid_d (S := S) T.κ₂ d T.second.B T.second.R c.second := by
  have g := (T.j₂.valid T.W.K ⟨_,T.W.small c.dk⟩ T.B T.R c.A).mp c.valid
  have eq : (T.j₂.map ⟨_,T.W.small c.dk⟩).val = d := T.A.double_fixes T.D c.dk
  rw [eq] at g
  exact g

theorem seed : Slice_d (S := S) d T.second.B T.second.R c.second κ T.κ₁ :=
  (c.valid₂ _ (T.second.ord.transitive _ T.move₂ _ T.move) _ T.move₂).1

theorem old (u : S.mem i κ) (v : S.mem j κ) (k : S.mem a d) (h : T.ground.Has p) :
    Cell_d (S := S) c.A.val i j a p ↔ Cell_d (S := S) c.first i j a p := by
  have b := T.W.ord.transitive _ c.dk _ k
  have t := T.j₁.cell c.A ⟨_,T.W.small u⟩ ⟨_,T.W.small v⟩ ⟨_,T.W.small b⟩
    ⟨_,T.W.small (T.ground.small h)⟩
  change Cell_d (S := S) c.A.val i j a p ↔ Cell_d (S := S) c.first
    (T.A.j _).val (T.A.j _).val (T.A.j _).val (T.A.j _).val at t
  rwa [T.A.fixes u,T.A.fixes v,T.A.fixes b,T.A.fixes (T.ground.small h)] at t

theorem right (u : S.mem i κ) (h : T.first.Has p) (s : S.MemberSubset E d) :
    Shade_d (S := S) T.first.B T.first.R c.first i κ E p ↔
      Shade_d (S := S) T.second.B T.second.R c.second i T.κ₁ E (T.σ p) := by
  let x : T.M₁.X.Domain := ⟨i,T.A.tr _ T.A.contains _ u⟩
  let q : T.M₁.X.Domain := ⟨p,T.A.image_down (T.first.small h)⟩
  have t := T.right.shade (T.A.j T.B) (T.A.j T.R) (T.A.j c.A) x T.A.firstPoint
    (T.A.j (c.param s)) q
  have f : (T.right.map x).val = i := T.A.sigma_fixes T.D u
  have g : (T.right.map T.A.firstPoint).val = T.κ₁ := T.A.sigma_moves T.D
  rw [T.right_j,T.right_j,T.right_j,T.right_j,f,g,T.σ_val q,c.param₁ s,c.param₂ s] at t
  exact t

end Paint
end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
