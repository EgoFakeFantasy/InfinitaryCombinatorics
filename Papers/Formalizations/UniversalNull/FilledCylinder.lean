import Formalizations.UniversalNull.ExtendedCylinder
import Formalizations.UniversalNull.DiagonalRealization

/-! Pulling a random section back along a cylinder replacement preserves
its normalized error bound, with the original error set as witness. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
variable (hw : M.IsOmega w) (py : pow P w)

include Z Z' inj all hw py in
theoremₛ move_filled (hk : M.mem k w) (hl : M.mem l w) (hn : M.mem n w) (hm : M.mem m w)
    (fp : Pieces_d pairs w P X N f) (act : UnaryAction_d pairs w P f h)
    (carry : Carries_d pairs w P f k n a l m b)
    {A' T' H' s' u' : N₀.Domain}
    (real : Realizes_d (pairing Z') A' T' (ι h) H') (su : Entry_d N₀ s' u' H')
    (old : Filled_d (pairing Z') (ι w) (ι l) (ι m) (ι b) (ι r) s') :
    Filled_d (pairing Z') (ι w) (ι k) (ι n) (ι a) (ι r) u' := by
  obtain_dep ⟨P',U,py',err,dense⟩ := old
  obtain_dep ⟨_,w',Q,h',hw',pq,_,ext,pull⟩ := real
  have nat := (checked_law Z Z' ι inj all hw py).1
  have eq := Z'.1.eq_of_same_members w' (ι w) (fun x => ⟨hw'.2 _ nat.1 x,nat.2 _ hw'.1 x⟩)
  subst w'
  have eq := Z'.1.eq_of_same_members Q P' (fun x => (pq x).trans (py' x).symm)
  subst Q
  have pre := ((pull s' u').mp su).2.2
  refine ⟨P',U,py',err,?_⟩
  intro t ht no x hx tx u hu xu
  obtain_dep ⟨y,hy,ty⟩ := attach Z' nat py' ((mem).mpr hm) (ι b) t
  obtain_dep ⟨v,hv,yv⟩ := unary_make Z' nat py' ((mem).mpr hl) y
  have uv := carry_new Z Z' ι inj all hw py hk hl hn hm fp act carry ext hu hv tx ty xu yv
  exact (pre u).mpr ⟨hu,v,dense t ht no y hy ty v hv yv,uv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
