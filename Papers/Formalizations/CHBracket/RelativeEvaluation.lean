import Formalizations.CHBracket.RelativeCollapse

/-!
# Evaluating graph predicates in a transitive ultrapower

The three-coordinate laws for functions and entries below do not
require a common bound on all functions in the source.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

namespace Power
variable {W : Frame (S := S) κ} {P : Index W} (V : Power P)
variable {n : ℕ}

abbrev forget (x : V.X.Domain) : S.Domain := x.val

theorem full (x : V.X.Domain) (y : S.Domain) :
    S.mem y (V.forget x) ↔ ∃ z : V.X.Domain, V.X.mem z x ∧ V.forget z = y :=
  ⟨fun m => ⟨⟨_,V.tr _ x.property _ m⟩,m,rfl⟩,fun ⟨_,m,e⟩ => e ▸ m⟩

theorem delta {φ : Formula 1 n} (h : φ.IsDelta0) (ρ : Env V.X n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l V.forget ρ) φ :=
  delta0_image_l V.forget (fun _ _ e => Subtype.ext e) V.full h ρ

theorem los_entry (f g h : P.Rep) :
    Rd_entry_d (V.value f) (V.value g) (V.value h) ↔
      P.Big (fun i => Rd_entry_d (P.val f i) (P.val g i) (P.val h i)) := by
  let r : Fin 3 → P.Rep := ![f,g,h]
  let ρ : Env V.X 3 := ⟨V.tag ∘ r,fun _ => V.tag f⟩
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have a : φ.IsDelta0 := rd_entry0_delta_l _ _ _
  have b : φ.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  exact (rd_entry0_sat_l W.zfc.1 (image_env_l V.forget ρ) (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((V.delta a ρ).symm.trans ((V.los φ b r ρ (fun _ => rfl)).trans (P.congr fun i _ =>
      rd_entry0_sat_l W.base.1 (P.sample r i) (.bound 0) (.bound 1) (.bound 2))))

theorem los_function (f g h : P.Rep) :
    Fn0_d (V.value f) (V.value g) (V.value h) ↔
      P.Big (fun i => Fn0_d (P.val f i) (P.val g i) (P.val h i)) := by
  let r : Fin 3 → P.Rep := ![f,g,h]
  let ρ : Env V.X 3 := ⟨V.tag ∘ r,fun _ => V.tag f⟩
  let φ : Formula 1 3 := fn0_m (.bound 0) (.bound 1) (.bound 2)
  have a : φ.IsDelta0 := fn0_delta_l _ _ _
  have b : φ.FreeClosed := fn0_m_freeClosed _ _ _ rfl rfl rfl
  exact (fn0_sat_l W.zfc.1 (image_env_l V.forget ρ) (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((V.delta a ρ).symm.trans ((V.los φ b r ρ (fun _ => rfl)).trans (P.congr fun i _ =>
      fn0_sat_l W.base.1 (P.sample r i) (.bound 0) (.bound 1) (.bound 2))))

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
