import Formalizations.CHBracket.ColorFamily
import Formalizations.CHBracket.CutFan

/-!
# Projecting the two-seed colouring

An arbitrary union of colours has a value in the second ultrapower
when the palette is internally finite. Its projection is the subjoin
computed from the partition in the product.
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

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables)
variable {i j p q a b d e f r s x y : S.Domain}
variable (π : Hom C.marking)
variable {N E I D B F U V A : S.Domain}
variable {H K W X : S.Domain} (c : T.Paint d)
open Palette

abbrev Colours (H) := π.Colours d c.second κ T.κ₁ H
abbrev Band (K U) := C.target.Band c.second κ T.κ₁ K U

theorem colours : ∃ H, C.Colours π c H ∧ C.source.Partition d H := by
  obtain ⟨H,h⟩ := π.colours d c.second κ T.κ₁
  exact ⟨H,h,π.partition_graph c.seed T.hw c.finite h⟩

theorem band (s : S.MemberSubset K d) :
    ∃ U, S.mem U T.D.U ∧ C.Band c K U := by
  obtain ⟨U,m,t⟩ := T.M₂.shade_in (T.D.j T.B) (T.D.j T.R) (T.D.j c.A)
    (T.A.secondPoint T.D) ⟨_,T.A.first_in_second T.D⟩ (T.D.j (c.param s))
  rw [c.param₂ s] at t
  exact ⟨U,m,t⟩

theorem project_colours (f : C.Colours π c H) (s : S.MemberSubset K d) :
    ∃ U V, S.mem U T.D.U ∧ C.Band c K U ∧ π.Maps U V ∧ C.source.Sum H K V := by
  obtain ⟨U,m,t⟩ := C.band c s
  obtain ⟨V,h⟩ := π.total (C.target.band_open t)
  exact ⟨U,V,m,t,h,π.sum c.seed T.hw c.finite f s ⟨U,t,h⟩⟩

theorem colour_hit (f : C.Colours π c H) (s : S.MemberSubset K d) (u : C.Band c K U)
    (g : C.source.Sum H K V) (l : S.mem e V) :
    π.Hit T.D.U T.κ₁ e U := by
  obtain ⟨W,X,m,t,v,h⟩ := C.project_colours π c f s
  have eq := C.source.sum_unique h g
  have ew := C.target.band_unique t u
  subst W X
  have o := C.target.band_open u
  exact ⟨m,o,C.target.last_early C.terminal.2 o,V,v,l⟩

end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
