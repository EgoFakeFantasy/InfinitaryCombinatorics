import Formalizations.UniversalNull.DenseForest
import Formalizations.UniversalNull.PrefixCompose
import Formalizations.UniversalNull.DiagonalOldClopen
import Formalizations.UniversalNull.RandomTraceFamily

/-! The modulus of a ground prefix map is enough to move an arbitrary new finite-level condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion BooleanZF Support RandomInput Prefix
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, N₀.mem y (ι x) ↔ ∃ t, M.mem t x ∧ ι t = y)
local_alias "tar" => kpair_interpretation_l N₀ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "mem" => image_member_l ι inj all
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
variable {l' k' x' y' P' X' T' R' b' D' V' p' q' : N₀.Domain}
    (prodX : M.IsCartesianProduct pairs X w P)
    (hN : M.mem N w) (fp : Pieces_d pairs w P X N f)
    (py' : N₀.IsPowerSetOf P' (ι w))
    (sys : System_d tar (ι w) P' X' T' R' b' D' V')

include Z Z' inj all in
theoremₛ pull_piece_point (xy : Point_d N₀ (ι f) k' x' l' y') :
    ∃ k x l y, Point_d M f k x l y ∧ ι k = k' ∧ ι x = x' ∧ ι l = l' ∧ ι y = y' := by
  obtain_dep ⟨r,s,rx,sy,rs⟩ := xy
  obtain_dep ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all rs
  obtain_dep ⟨k,x,ax,rfl,rfl⟩ := image_kpair_pull_l kp Z'.1 ι inj all rx
  obtain_dep ⟨l,y,sy₁,rfl,rfl⟩ := image_kpair_pull_l kp Z'.1 ι inj all sy
  exact ⟨k,x,l,y,⟨a,b,ax,sy₁,ab⟩,rfl,rfl,rfl,rfl⟩

include Z Z' inj all in
theoremₛ image_piece_point :
    Point_d N₀ (ι f) (ι k) (ι x) (ι l) (ι y) ↔ Point_d M f k x l y := by
  constructor
  · intro xy
    obtain_dep ⟨_,_,_,_,p,ek,ex,el,ey⟩ := pull_piece_point Z Z' ι inj all xy
    rwa [inj ek,inj ex,inj el,inj ey] at p
  rintro ⟨r,s,rx,sy,rs⟩
  exact ⟨ι r,ι s,image_kpair_l ι all rx,image_kpair_l ι all sy,(edge r s f).mp rs⟩

include Z Z' inj all prodX fp in
theoremₛ points_in_extension (hk : N₀.mem k' (ι w)) (hx : N₀.mem x' (ι P)) :
    ∃ l, N₀.mem l (ι w) ∧ ∃ y, N₀.mem y (ι P) ∧ Point_d N₀ (ι f) k' x' l y := by
  obtain_dep ⟨k,hk₀,rfl⟩ := (all w k').mp hk
  obtain_dep ⟨x,hx₀,rfl⟩ := (all P x').mp hx
  obtain_dep ⟨l,hl,y,hy,xy⟩ := point_at Z prodX fp hk₀ hx₀
  exact ⟨ι l,(mem).mpr hl,ι y,(mem).mpr hy,(image_piece_point Z Z' ι inj all).mpr xy⟩

include hw py Z' inj all prodX hN fp py' sys in
theoremₛ reindex_in_extension (hp : N₀.mem p' D') :
    ∃ q, N₀.mem q D' ∧ Reindexed_d N₀ (ι w) (ι P) (ι f) p' q := by
  have dense := ((checked_law Z Z' ι inj all hw py).2 P' py').1
  apply dense_reindex Z' sys dense (fun _ hk _ hx => points_in_extension Z Z' ι inj all prodX fp hk hx) _ hp
  intro n' hn'
  obtain_dep ⟨n,hn,rfl⟩ := (all w _).mp hn'
  obtain_dep ⟨m,hm,nm,Nm,modu⟩ := Prefix.modulus Z hw py prodX hN fp hn
  refine ⟨ι m,(mem).mpr hm,?_,?_,?_⟩
  · intro i hi
    obtain_dep ⟨j,hj,rfl⟩ := (all n i).mp hi
    exact (mem).mpr (nm j hj)
  · intro k' x' l' y' xy off
    obtain_dep ⟨k,x,l,y,p,rfl,rfl,rfl,rfl⟩ := pull_piece_point Z Z' ι inj all xy
    obtain ⟨kl,xx⟩ := (fp.2 _ _ _ _ p).1 (.inl fun i => off ((mem).mpr (Nm k i)))
    exact ⟨congrArg ι kl,congrArg ι xx⟩
  intro k' hk' x' hx' u' hu' xu l' y' j' v' xy uv
  obtain_dep ⟨k,x,l,y,a,rfl,rfl,rfl,rfl⟩ := pull_piece_point Z Z' ι inj all xy
  obtain_dep ⟨i,u,j,v,b,ik,rfl,rfl,rfl⟩ := pull_piece_point Z Z' ι inj all uv
  obtain rfl := inj ik
  obtain ⟨hk,hx,hl,hy⟩ := point_domain Z prodX fp a
  obtain_dep ⟨v₁,_,uv₁,yv⟩ := modu _ hk _ hx _ hl _ hy a _ ((mem).mp hu') ((old_agree ι inj all).mp xu)
  obtain ⟨rfl,rfl⟩ := point_unique Z fp uv₁ b
  exact ⟨rfl,(old_agree ι inj all).mpr yv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
