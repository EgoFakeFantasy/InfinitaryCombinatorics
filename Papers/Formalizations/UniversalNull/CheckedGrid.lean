import Formalizations.UniversalNull.QuotientTransfer
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! Check the entire relative product order before forming its fibre.
No preservation of arbitrary suprema under the check map is needed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {A B C E H J K Y U G S z F L W O : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {I Q u v : M.Domain}

variable {N : Structure.{u}} (L₀ : N.Models ZFC) (e : M.Domain → N.Domain)
  (inj : Function.Injective e) (full : ∀ q v, N.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
local_alias "target" => kpair_interpretation_l N (And.left L₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l L₀)))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) L₀.1
local_alias "member" => image_member_l e inj full
include Z L₀ inj full

theoremₛ check_part (part : PositivePart_d M A R z D V) :
    PositivePart_d N (e A) (e R) (e z) (e D) (e V) := by
  constructor
  · intro v
    constructor
    · intro hv
      obtain_dep ⟨a,ha,rfl⟩ := (full D v).mp hv
      obtain ⟨h,ne⟩ := (part.1 a).mp ha
      exact ⟨(member).mpr h,fun eq => ne (inj eq)⟩
    rintro ⟨h,ne⟩
    obtain_dep ⟨a,ha,rfl⟩ := (full A v).mp h
    exact (member).mpr ((part.1 a).mpr ⟨ha,fun eq => ne (congrArg e eq)⟩)
  intro v u
  constructor
  · intro vu
    obtain_dep ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp L₀.1 e inj full vu
    obtain ⟨ha,hb,r⟩ := (part.2 a b).mp ab
    exact ⟨(member).mpr ha,(member).mpr hb,(edge a b R).mp r⟩
  rintro ⟨hv,hu,vu⟩
  obtain_dep ⟨a,ha,rfl⟩ := (full D v).mp hv
  obtain_dep ⟨b,hb,rfl⟩ := (full D u).mp hu
  exact (edge a b V).mp ((part.2 a b).mpr ⟨ha,hb,(edge a b R).mpr vu⟩)

theoremₛ check_projection (pr : Projection_d pairs D V I T p) :
    Projection_d target (e D) (e V) (e I) (e T) (e p) := by
  refine ⟨image_function_l e inj full pr.1,?_,?_,?_⟩
  · intro v hv
    obtain_dep ⟨u,hu,rfl⟩ := (full I v).mp hv
    obtain_dep ⟨a,ha,au⟩ := pr.2.1 u hu
    exact ⟨e a,(member).mpr ha,(edge a u p).mp au⟩
  · intro v w i j vi wj vw
    obtain_dep ⟨a,u,au,rfl,rfl⟩ := image_entry_pull_l kp L₀.1 e inj full vi
    obtain_dep ⟨b,t,bt,rfl,rfl⟩ := image_entry_pull_l kp L₀.1 e inj full wj
    exact (edge u t T).mp (pr.2.2.1 a b u t au bt ((edge a b V).mpr vw))
  intro v i vi j hj ji
  obtain_dep ⟨a,u,au,rfl,rfl⟩ := image_entry_pull_l kp L₀.1 e inj full vi
  obtain_dep ⟨t,ht,rfl⟩ := (full I j).mp hj
  obtain_dep ⟨b,hb,ba,bt⟩ := pr.2.2.2 a u au t ht ((edge t u T).mpr ji)
  exact ⟨e b,(member).mpr hb,(edge b a V).mp ba,(edge b t p).mp bt⟩

theoremₛ check_ceiling (read : ∀ a i, ent a i p ↔ M.mem a D ∧ Ceiling_d M R U a i) :
    ∀ x y, Entry_d N x y (e p) ↔ N.mem x (e D) ∧ Ceiling_d N (e R) (e U) x y := by
  intro x y
  constructor
  · intro xy
    obtain_dep ⟨a,i,ai,rfl,rfl⟩ := image_entry_pull_l kp L₀.1 e inj full xy
    obtain ⟨ha,hi,least⟩ := (read a i).mp ai
    refine ⟨(member).mpr ha,(member).mpr hi,?_⟩
    intro v hv
    obtain_dep ⟨u,hu,rfl⟩ := (full U v).mp hv
    exact (edge i u R).symm.trans ((least u hu).trans (edge a u R))
  rintro ⟨hx,hy,least⟩
  obtain_dep ⟨a,ha,rfl⟩ := (full D x).mp hx
  obtain_dep ⟨i,hi,rfl⟩ := (full U y).mp hy
  exact (edge a i p).mp ((read a i).mpr ⟨ha,hi,fun u hu => (edge i u R).trans
    ((least (e u) ((member).mpr hu)).trans (edge a u R).symm)⟩)

theoremₛ check_grid (grid : Grid_d M D V E J p q C H) :
    Grid_d N (e D) (e V) (e E) (e J) (e p) (e q) (e C) (e H) := by
  constructor
  · intro v
    constructor
    · intro hv
      obtain_dep ⟨c,hc,rfl⟩ := (full C v).mp hv
      obtain_dep ⟨a,ha,b,hb,key,i,ai,bi⟩ := (grid.1 c).mp hc
      exact ⟨e a,(member).mpr ha,e b,(member).mpr hb,image_kpair_l e full key,e i,
        (edge a i p).mp ai,(edge b i q).mp bi⟩
    rintro ⟨x,hx,y,hy,key,i,xi,yi⟩
    obtain_dep ⟨a,u,au,rfl,rfl⟩ := image_entry_pull_l kp L₀.1 e inj full xi
    obtain_dep ⟨b,hb,rfl⟩ := (full E y).mp hy
    obtain_dep ⟨c,cp⟩ := (pairs).total a b
    exact (full C v).mpr ⟨c,(grid.1 c).mpr ⟨a,(member).mp hx,b,hb,cp,u,au,(edge b u q).mpr yi⟩,
      kpair_unique_l N L₀.1 (image_kpair_l e full cp) key⟩
  have coords c d (hc : M.mem c C) (hd : M.mem d C) :
      Coordinate_d M V J c d ↔ Coordinate_d N (e V) (e J) (e c) (e d) := by
    obtain_dep ⟨a,_,b,_,cp,_⟩ := (grid.1 c).mp hc
    obtain_dep ⟨x,_,y,_,dp,_⟩ := (grid.1 d).mp hd
    exact (coord cp dp).trans ((and_congr (edge a x V) (edge b y J)).trans
      (coord (image_kpair_l e full cp) (image_kpair_l e full dp)).symm)
  intro x y
  constructor
  · intro xy
    obtain_dep ⟨c,d,cd,rfl,rfl⟩ := image_entry_pull_l kp L₀.1 e inj full xy
    obtain ⟨hc,hd,le⟩ := (grid.2 c d).mp cd
    exact ⟨(member).mpr hc,(member).mpr hd,(coords c d hc hd).mp le⟩
  rintro ⟨hx,hy,le⟩
  obtain_dep ⟨c,hc,rfl⟩ := (full C x).mp hx
  obtain_dep ⟨d,hd,rfl⟩ := (full C y).mp hy
  exact (edge c d H).mp ((grid.2 c d).mpr ⟨hc,hd,(coords c d hc hd).mpr le⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
