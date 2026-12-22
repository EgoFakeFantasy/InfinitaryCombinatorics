import Formalizations.UniversalNull.SidePartition
import Formalizations.UniversalNull.DiagonalAbsolute

/-! A strict majority survives every sufficiently small clopen deletion, uniformly in old partitions. -/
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
open Prefix RandomInput Forest Insertion

include hw py in
theoremₛ fill_half_at (split : TwoParts_d M U I J) (cj : Clopen_d M w P J)
    (hj : M.mem j w) (ij : M.mem i j) (tiny : Tiny_d pairs w j J)
    (small : AtMostHalf_d pairs w P I s) : HalfAt_d pairs w P U s i := by
  obtain_dep ⟨V,X,Y,err,cx,cy,part,⟨n,hn,f,⟨ff,inj⟩,tail⟩,hit⟩ := small j hj
  obtain_dep ⟨W,ew,un⟩ := error_add Z hw py hj ij err ⟨open_of_clopen cj,light Z P tiny⟩
  obtainₛ T,off := ⟪Y ∪ J⟫
  have ft : fn f X T := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro x hx
    obtain_dep ⟨y,hy,xy⟩ := ff.2.2 _ hx
    exact ⟨y,(off y).mpr (.inl hy),xy⟩
  refine ⟨W,X,T,ew,cx,clopen_union Z hw cy cj off,⟨?_,?_⟩,⟨n,hn,f,⟨ft,inj⟩,tail⟩,?_⟩
  · intro x
    rw [split.1 x,part.1 x,off x,or_assoc]
  · intro x xx xt
    exact ((off x).mp xt).elim (part.2 _ xx) (split.2 _ ((part.1 _).mpr (.inl xx)))
  intro x xs xu out
  exact hit x xs (((split.1 x).mp xu).resolve_right (fun h => out ((un _).mpr (.inr h))))
    (fun h => out ((un _).mpr (.inl h)))

variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    {P' s' : N₁.Domain} (power : N₁.IsPowerSetOf P' (ι w))

include Z hw py Z' inj all power in
theoremₛ stable_majority (maj : Majority_d (pairing Z') (ι w) (ι U) s') :
    ∃ j, M.mem j w ∧ ∀ I J, TwoParts_d M U I J → Clopen_d M w P I → Clopen_d M w P J →
      Tiny_d pairs w j J → Majority_d (pairing Z') (ι w) (ι I) s' := by
  have nat := (checked_law Z Z' ι inj all hw py).1
  have dense := ((checked_law Z Z' ι inj all hw py).2 P' power).1
  obtain_dep ⟨U',ex⟩ := expand Z' (ι w) P' (ι U)
  apply Classical.byContradiction
  intro no
  apply maj P' U' power ex
  intro i' hi'
  obtain_dep ⟨i,hi,rfl⟩ := (all w _).mp hi'
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i hi
  apply Classical.byContradiction
  intro bad
  apply no
  refine ⟨j,hj,?_⟩
  intro I J split ci cj tiny
  obtain_dep ⟨V',I',J',ev,ei,ej,_,cj',parts⟩ := expand_parts Z hw py Z' ι inj all power split ci cj
  have same := Z'.1.eq_of_same_members V' U' fun x => (ev x).trans (ex x).symm
  subst V'
  have tr x (hx : M.mem x P) := (expand_clopen Z' nat dense (check_clopen ι inj all cj) ej).2
    (ι x) ((image_member_l ι inj all).mpr hx)
  have tiny' := (check_tiny Z Z' ι inj all hw nat py cj.1
    (fun x h => (tr x h).trans (image_member_l ι inj all)) hj).mpr tiny
  apply (majority_iff Z' power ei).mpr
  intro sm
  exact bad (fill_half_at Z' nat power parts cj' ((image_member_l ι inj all).mpr hj)
    ((image_member_l ι inj all).mpr sj.predecessor_mem) tiny' sm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
