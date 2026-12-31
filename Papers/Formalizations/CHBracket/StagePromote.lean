import Formalizations.CHBracket.StageCommon
import Formalizations.CHBracket.GradeHalves

/-!
# Advancing a local representative of the name

Choose a later term after a common threshold for the new budget. Its
root is then strengthened to meet the earlier tail commitments.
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
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
namespace ReadingRows
variable {g₀ : Grades π w}

namespace Readout
variable (v₀ : Readout g₀ α F d₀)
include v₀

theorem promote (iv : g₀.Intervals) (hl : S.mem l w) (new : g₀.Budget B)
    (old : Realize g₀ α F d₀ n A x)
    (t : g₀.Budget T) (sub : S.MemberSubset T A) (back : g₀.BackOf α T) :
    ∃ r, g₀.Save T x r ∧ Realize g₀ α F d₀ l B r := by
  obtain ⟨a,_,da,j,hj,_,p,hp,lp,o,v⟩ := old
  obtain ⟨b,m,ab,hm,n'⟩ := v₀.threshold da new.2
  obtain ⟨k,hk,jk,lk,mk⟩ := later_three π.z v₀.hw hj hl hm
  obtain ⟨c,q,bc,lq⟩ := v₀.choose b (sub_trans π v₀.ld da ab) k hk
  have ac := sub_trans π da.1 ab bc
  have dc := sub_trans π v₀.ld da ac
  have v' : Steady g₀ α F T c j := by
    rintro i ei ia m' hm' ⟨z,z',e⟩
    exact settles_down g₀ da.1 (v i ei ia m' hm' ⟨z,z',sub _ e⟩) ac (fun _ a => a)
  obtain ⟨u,r,cu,f,s⟩ := v₀.common dc hj hk jk (label_down π lp ac) lq t back v'
  have kp' := ZF.modelsKP (ZFC.models_zf_l π.z)
  have ok := (v₀.hw.isOrdinal kp').mem hk
  have kl : ¬ S.mem k l := fun z => KP.mem_irrefl_d kp' _ (ok.transitive _ lk _ z)
  have rx := π.rebase_mono o.1 s.2.1 s.2.2.1 f.2 o.2 (sub_trans π da.1 ac cu).2
  have z := steady_down g₀ ab.1 n' (sub_trans π ab.1 bc cu) (ok.transitive.memberSubset mk)
  exact ⟨r,g₀.save_interval iv s (π.rebase_le o.1).1 (π.rebase_le o.1).2 rx,
    u,cu.1.1,sub_trans π v₀.ld dc cu,k,hk,kl,q,lq.2.1,label_down π lq cu,f,z⟩

theorem advance (iv : g₀.Intervals) (comb : π.Combines)
    (hn : S.mem l w) (a : g₀.Budget A) (b : g₀.Budget B) (hp : π.Has p)
    (u : ∀ r, S.mem r U ↔ π.Has r ∧ Realize g₀ α F d₀ n A r)
    (v : ∀ r, S.mem r V ↔ π.Has r ∧ Realize g₀ α F d₀ l B r)
    (old : π.PrefixDense α U p) :
    ∃ q, g₀.Save A p q ∧ π.PrefixDense α V q := by
  have op : π.RootOpen α V := by
    intro x hx y d
    exact (v _).mpr ⟨(π.rebase_le d).1,realize_down g₀ v₀.ld ((v _).mp hx).2 d⟩
  refine g₀.patch v₀.hw comb v₀.ak op a.1 a.2 hp ?_
  intro T mask sub back x hx e
  obtain ⟨z,hz,o⟩ := old _ hx e
  have t : g₀.Budget T := ⟨mask,ZF.finite_subset_l _ (ZFC.models_zf_l π.z) a.2 sub⟩
  obtain ⟨r,s,d⟩ := v₀.promote iv hn b ((u _).mp hz).2 t sub back
  exact ⟨r,(v _).mpr ⟨s.2.1,d⟩,g₀.save_trans (g₀.rebase_save back o) s⟩

end Readout
end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
