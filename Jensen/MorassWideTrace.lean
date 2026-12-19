import MorassCommonCut

/-! # The full enlargement fills the supremum

The trace is computed by the ordinals of a single hull. Local
injections below the visible small layers fill every gap.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

namespace Enlargement
variable (big : Enlargement Z ω T A κ β U L B W E s p i X r κ Y)
include big

theoremₛ cover_point (zb : M.mem z β) (zy : M.mem z Y) :
    ∃ b, M.mem b β ∧ M.mem b X ∧ M.mem z b := by
  obtainₛ q, one := ⟪{z}⟫
  have fin := (tiny_single Z big.arc.hw z).finite (fun x m => (one x).mp m)
  obtain ⟨e,er⟩ := big.op.ne
  obtain ⟨w,n,H,J,a,_,_,sample,h,g,qj,_⟩ :=
    big.capture er fin (fun _ m => ((one _).mp m).symm ▸ zy)
  obtain ⟨I,u⟩ := (big.src.cut (a.earlier big.src.ord).1.1).hull
    (sub_comp (big.kl.1.transitive _ big.ik) big.std.1.2.2.1.1)
    sample.2.2.1 sample.2.2.1
  obtain ⟨b,bb,bx,cap⟩ := (big.cmp.2.2.2.2 _ _ sample _ _ g u).1
  exact ⟨b,bb,bx,cap _ zb (qj _ ((one _).mpr rfl))⟩

theoremₛ floor : Floor_d (pairs Z) ω U Y := by
  obtain ⟨_,⟨_,a⟩,b,_⟩ := big.arc.read.mp big.loc.1
  exact b.closed big.arc.hw a big.hull.1 big.hull.2.1.2.2.2.1

theoremₛ limit (bounded : ¬ CofinalTrace_d β X) :
    ∃ δ, M.mem δ β ∧ TraceSup_d β X δ ∧ SmallLimit_d (pairs Z) ω κ δ ∧ Slice_d β Y δ := by
  obtain ⟨τ,layer⟩ := (big.arc.read.mp big.loc.1).2.1
  obtain ⟨δ,read⟩ := slice_ex Z β Y
  have bo := big.sm.2.1
  have tr : M.TransitiveSet δ := by
    intro z zd t tz
    obtain ⟨zb,zy⟩ := (read _).mp zd
    obtain ⟨x,xb,xx,zx⟩ := big.cover_point zb zy
    have sub := big.visit.1.1.1.fill big.arc.hw layer big.floor big.hull.1 big.sub big.wk
      big.ky big.hull.2.1.1 xb xx
    exact (read _).mpr ⟨bo.transitive _ zb _ tz,sub _ ((bo.mem xb).transitive _ zx _ tz)⟩
  have o := KP.ordinal_of_transitive_l (ZF.modelsKP Z) tr (fun _ m => bo.mem (read.left _ m))
  have kd := (read _).mpr ⟨big.sm.1,big.ky⟩
  have cof z (zd : M.mem z δ) := big.cover_point (read.left z zd) (read.right z zd)
  have db : M.mem δ β := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) o bo with eq|lt|lt
    · exact (bounded fun z zb => cof z (eq.symm ▸ zb)).elim
    · exact lt
    exact (bounded fun z zb => cof z (o.transitive _ lt _ zb)).elim
  have sup' : TraceSup_d β X δ := by
    refine ⟨⟨o,⟨κ,kd⟩,?_⟩,fun z => ⟨cof z,?_⟩⟩
    · intro z zd
      obtain ⟨b,bb,bx,zb⟩ := cof _ zd
      exact ⟨b,(read _).mpr ⟨bb,big.sub _ bx⟩,zb⟩
    rintro ⟨b,bb,bx,zb⟩
    exact o.transitive _ ((read _).mpr ⟨bb,big.sub _ bx⟩) _ zb
  exact ⟨δ,db,sup',big.visit.1.1.1.supremum sup' kd,read⟩

end Enlargement

end InfinitaryCombinatorics.Jensen.Morass
