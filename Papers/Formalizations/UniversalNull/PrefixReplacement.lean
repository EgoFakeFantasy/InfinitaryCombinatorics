import Formalizations.UniversalNull.PrefixNull

/-! Single replacements between cylinders of different lengths.
The dyadic tests compare mass after normalization within each cylinder. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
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

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Replaces_d / replaces_m (w P n a m b x y) in M using K₀ :=
  ⟪∃ u ∈ P, attach_sat_l(w,n,a,u,x) ∧ attach_sat_l(w,m,b,u,y)⟫

set_predicate Replacement_d / replacement_m () bound in M using K₀ :=
  ⟪∀ w P n m a b, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    n ∈ w → m ∈ w → ∃ C D h, tube_sat_l(P,n,a,C) ∧ tube_sat_l(P,m,b,D) ∧
      Formula.satisfies_isBijectionFromTo_iff(h,C,D) ∧
      (∀ x y, entry_sat_l(x,y,h) ↔ x ∈ C ∧ y ∈ D ∧ Replaces_d(w,P,n,a,m,b,x,y)) ∧
      ∀ X, X ⊆ C → ∃ Y, Y ⊆ D ∧ (∀ y, y ∈ Y ↔ ∃ x ∈ X, entry_sat_l(x,y,h)) ∧
        (CantorMass.open_sat_l(w,P,X) ↔ CantorMass.open_sat_l(w,P,Y)) ∧
        (clopen_sat_l(w,P,X) ↔ clopen_sat_l(w,P,Y)) ∧
        (CantorMass.null_sat_l(w,P,X) ↔ CantorMass.null_sat_l(w,P,Y)) ∧
        ∀ k ∈ w, ∀ i j, Formula.satisfies_isOrdinalAddition_iff(i,n,k) →
          Formula.satisfies_isOrdinalAddition_iff(j,m,k) →
          (CantorMass.light_sat_l(w,P,i,X) ↔ CantorMass.light_sat_l(w,P,j,Y))⟫
end

theoremₛ invert (hw : M.IsOmega w) (power : pow P w)
    (s : M.MemberSubset X P) (q : Slice_d pairs w P m b X U)
    (hm : M.mem m w) :
    Pull_d pairs w P m b U X := by
  intro x
  constructor
  · intro hx
    obtain_dep ⟨u,hu,xu⟩ := attach Z hw power hm b x
    exact ⟨s x hx,u,(q u).mpr ⟨hu,x,hx,xu⟩,xu⟩
  rintro ⟨xp,u,hu,xu⟩
  obtain_dep ⟨_,y,hy,yu⟩ := (q u).mp hu
  exact (injective Z hw power (s y hy) xp yu xu) ▸ hy

theoremₛ replacement_in_model : Replacement_d pairs := by
  intro w P n m a b hw power hn hm
  obtain_dep ⟨C,src⟩ := tube Z P n a
  obtain_dep ⟨D,tgt⟩ := tube Z P m b
  obtainₛ h,fn,graph := ⟪x ∈ C ↦ y ∈ D | y ∈ D ∧ replaces_sat_l(w,P,n,a,m,b,x,y)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨u,hu,ux⟩ := strip Z hw power ((src x).mp hx).2
    obtain_dep ⟨y,hy,uy⟩ := attach Z hw power hm b u
    exact ⟨y,(tgt y).mpr ⟨hy,uy.1⟩,u,hu,ux,uy⟩
  case unique =>
    rintro x _ y z ⟨hy,u,hu,ux,uy⟩ ⟨hz,v,hv,vx,vz⟩
    have eq := injective Z hw power hu hv ux vx
    subst v
    exact unique Z hw power hm ((tgt y).mp hy).1 ((tgt z).mp hz).1 uy vz
  refine ⟨C,D,h,src,tgt,⟨⟨fn,?_⟩,?_⟩,graph,?_⟩
  · intro x z y xy zy
    obtain_dep ⟨hx,_,u,hu,ux,uy⟩ := (graph x y).mp xy
    obtain_dep ⟨hz,_,v,hv,vz,vy⟩ := (graph z y).mp zy
    have eq := injective Z hw power hu hv uy vy
    subst v
    exact unique Z hw power hn ((src x).mp hx).1 ((src z).mp hz).1 ux vz
  · intro y hy
    obtain_dep ⟨u,hu,uy⟩ := strip Z hw power ((tgt y).mp hy).2
    obtain_dep ⟨x,hx,ux⟩ := attach Z hw power hn a u
    have xc := (src x).mpr ⟨hx,ux.1⟩
    exact ⟨x,xc,(graph x y).mpr ⟨xc,hy,u,hu,ux,uy⟩⟩
  intro X xc
  obtain_dep ⟨U,fromX⟩ := pull_exists Z w P n a X
  obtain_dep ⟨Y,toY⟩ := slice_exists Z w P m b U
  have xp x (hx : M.mem x X) := ((src x).mp (xc x hx)).1
  have yp y (hy : M.mem y Y) := ((toY y).mp hy).1
  have up u (hu : M.mem u U) := ((fromX u).mp hu).1
  have toX : Slice_d pairs w P n a U X := by
    intro x
    constructor
    · intro hx
      obtain_dep ⟨u,hu,ux⟩ := strip Z hw power ((src x).mp (xc x hx)).2
      exact ⟨xp x hx,u,(fromX u).mpr ⟨hu,x,hx,ux⟩,ux⟩
    rintro ⟨hx,u,hu,ux⟩
    obtain_dep ⟨_,v,hv,uv⟩ := (fromX u).mp hu
    exact (unique Z hw power hn (xp v hv) hx uv ux) ▸ hv
  have fromY := invert Z hw power up toY hm
  have yd y (hy : M.mem y Y) : M.mem y D := by
    obtain_dep ⟨py,_,_,uy⟩ := (toY y).mp hy
    exact (tgt y).mpr ⟨py,uy.1⟩
  refine ⟨Y,yd,?_,?_,?_,(null_slice Z hw power hn up toX).symm.trans
    (null_slice Z hw power hm up toY),?_⟩
  · intro y
    constructor
    · intro hy
      obtain_dep ⟨_,u,hu,uy⟩ := (toY y).mp hy
      obtain_dep ⟨pu,x,hx,ux⟩ := (fromX u).mp hu
      exact ⟨x,hx,(graph x y).mpr ⟨xc x hx,yd y hy,u,pu,ux,uy⟩⟩
    rintro ⟨x,hx,xy⟩
    obtain_dep ⟨_,dy,u,pu,ux,uy⟩ := (graph x y).mp xy
    exact (toY y).mpr ⟨((tgt y).mp dy).1,u,(fromX u).mpr ⟨pu,x,hx,ux⟩,uy⟩
  · exact ⟨fun op => push_open Z hw power hm toY (pull_open Z hw power hn fromX op),
      fun op => push_open Z hw power hn toX (pull_open Z hw power hm fromY op)⟩
  · exact ⟨fun cl => push_clopen Z hw power hm toY (pull_clopen Z hw power hn fromX cl),
      fun cl => push_clopen Z hw power hn toX (pull_clopen Z hw power hm fromY cl)⟩
  intro k hk i j ni mj
  exact ⟨fun l => push_light Z hw power hm hk mj up toY (pull_light Z hw power hn hk ni xp fromX l),
    fun l => push_light Z hw power hn hk ni up toX (pull_light Z hw power hm hk mj yp fromY l)⟩

def replacement : Sentence := ⟨replacement_m,replacement_m_freeClosed⟩

theoremₛ derives_replacement : Derives ZFC replacement := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (replacement_sat_l I₀ z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (replacement_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
