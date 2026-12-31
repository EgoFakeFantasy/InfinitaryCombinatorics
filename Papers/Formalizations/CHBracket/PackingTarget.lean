import Formalizations.CHBracket.PackingBuild
import Formalizations.CHBracket.PoolLanding

/-!
# The regular open target of the backwards induction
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
namespace Packing
open Transfer
variable {k B R L N E I D W A H Y X U V Z₀ F G C K J O T Q P M
  p q r s x y z i j a b c t u v n m f g h l e α β γ δ : S.Domain}
variable (π : Filtration S)

abbrev Target (C κ K N I D W z p) :=
  Lands_d (S := S) π.k π.B π.R C κ K N I D W z p

theorem target (C κ K N I D W z : S.Domain) :
    ∃ Y, Open_d (S := S) π.B π.R Y ∧ ∀ p, S.mem p Y ↔ π.Has p ∧ Target π C κ K N I D W z p := by
  have h := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  obtainₛ Y, f := ⟪p ∈ B | lands_sat_l(k,B,R,C,κ,K,N,I,D,W,z,p)⟫
  refine ⟨Y,⟨fun _ a => ((f _).mp a).1,?_,?_⟩,f⟩
  · intro p m q l e
    obtain ⟨v,t⟩ := (f _).mp m
    exact (f _).mpr ⟨l,fun _ b h' => t _ b (π.trans b l v h' e)⟩
  intro p m d
  refine (f _).mpr ⟨m,fun q l e => ?_⟩
  obtain ⟨r,u,y,v⟩ := d _ l e
  obtain ⟨s,b',z',t⟩ := ((f _).mp v).2 _ u (π.refl u)
  exact ⟨s,b',π.trans b' u l z' y,t⟩

theorem terminal (n : S.mem x N) (e : Rd_entry_d x π.k I) (t : Rd_entry_d x s D)
    (u : π.Has s) (h : π.Has p) (r : π.Le p s)
    (d : S.mem x W → Shade_d (S := S) π.B π.R C z κ K p) :
    Target π C κ K N I D W z p := by
  intro q l v
  refine ⟨q,l,π.refl l,x,n,s,u,e,t,π.trans l h u v r,?_⟩
  exact fun m _ i j => d m _ i (π.trans i l h j v)

theorem values (h : Open_d (S := S) π.B π.R Y)
    (t : ∀ p, S.mem p Y ↔ π.Has p ∧ Target π C κ K N I D W z p)
    (cuts : Fn0_d N J I) (nodes : Fn0_d N π.B D)
    (top : ∀ i, S.mem i J → π.Valid i)
    (rise : ∀ x y i j, Rd_entry_d x y E → Rd_entry_d x i I → Rd_entry_d y j I → S.mem i j)
    (ok : Cert_d (S := S) π.k π.B π.R π.L κ C K N E I D W z u F) :
    Values π N E I D F Y := by
  have give x i s U (m : S.mem x N) (e : Stamp_d (S := S) I D F x i s U) :
      Open_d (S := S) π.B π.R U ∧
        (S.mem x W → Coloured_d (S := S) π.B π.R C z κ K U) ∧
        ∀ y, S.mem y N → Rd_entry_d x y E → ∃ j r V, Stamp_d (S := S) I D F y j r V ∧
          Proceed_d (S := S) π.k π.B π.R π.L i U j r V := by
    obtain ⟨i',s',U',f,o,_,v,w⟩ := ok _ m
    obtain rfl := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l π.z)) cuts).1.2 _ _ _ e.1 f.1
    obtain rfl := e.2.2.2 _ f.2.2.1
    exact ⟨o,v,w⟩
  refine ⟨h,fun _ _ m => (nodes.bound_l m).2,
    fun _ _ m => top _ (cuts.bound_l m).2,rise,
    fun _ _ _ _ m e => (give _ _ _ _ m e).1,?_,fun _ _ _ _ _ m e => (give _ _ _ _ m e).2.2 _⟩
  intro x s U m e p k r
  obtain ⟨o,b,_⟩ := give x π.k s U m e
  have j := o.1 _ k
  exact (t _).mpr ⟨j,terminal π m e.1 e.2.1 (nodes.bound_l e.2.1).2 j r (fun a => b a p k)⟩

end Packing
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
