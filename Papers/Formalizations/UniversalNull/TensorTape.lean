import Formalizations.UniversalNull.TapeIndex

/-! Coding a nonempty finite tuple by all the bits of a real, and
applying a common map to each coordinate. -/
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
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)

section
variable (M : Structure.{u})
set_predicate Packed_d / packed_m (w E J u f) in M :=
  ⟪∀ c ∈ E, ∀ x, entry_sat_l(c,x,f) → tape_sat_l(w,J,c,w,u,x)⟫

set_predicate ApplyTracks_d / applyTracks_m (w P E J f u v) in M :=
  ⟪∀ c ∈ E, ∀ x ∈ P, ∀ y ∈ P, tape_sat_l(w,J,c,w,u,x) →
    tape_sat_l(w,J,c,w,v,y) → entry_sat_l(x,y,f)⟫
end
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Tensor_d / tensor_m (w P E J f h) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,P,P) ∧
    ∀ u v, entry_sat_l(u,v,h) → applyTracks_sat_l(w,P,E,J,f,u,v)⟫

include Z py index in
theoremₛ pack (ff : fn f E P) : ∃ u, M.mem u P ∧ Packed_d M w E J u f := by
  obtainₛ u,write := ⟪k ∈ w | ∃ c ∈ E, ∃ i ∈ w, bit_sat_l(J,c,i,w,k) ∧
    ∃ x, entry_sat_l(c,x,f) ∧ i ∈ x⟫
  refine ⟨u,(py u).mpr (fun k h => ((write k).mp h).1),?_⟩
  intro c hc x cx i hi k bit
  constructor
  · intro ku
    obtain_dep ⟨_,d,_,j,_,bit',y,dy,jy⟩ := (write k).mp ku
    obtain ⟨rfl,rfl⟩ := index.2.2.1 c i d j k bit bit'
    exact (ff.1.2 _ _ _ dy cx) ▸ jy
  intro ix
  obtain_dep ⟨l,hl,bl⟩ := index.1 c hc i hi
  exact (write k).mpr ⟨index.2.1 c i l k bl bit ▸ hl,c,hc,i,hi,bit,x,cx,ix⟩

include Z hw py index

theoremₛ unpack (u : M.Domain) : ∃ f, fn f E P ∧ Packed_d M w E J u f := by
  obtainₛ f,ff,read := ⟪c ∈ E ↦ x ∈ P | x ∈ P ∧ tape_sat_l(w,J,c,w,u,x)⟫ using pairs
  case total => exact fun c _ => read_track Z py index c u
  case unique => exact fun _ hc _ _ x y => track_eq Z hw py index hc x.1 y.1 x.2 y.2
  exact ⟨f,ff,fun c _ x cx => ((read c x).mp cx).2.2⟩

theoremₛ tracks_ext (hu : M.mem u P) (hv : M.mem v P)
    (same : ∀ c, M.mem c E → ∀ x, M.mem x P → ∀ y, M.mem y P →
      Tape_d M w J c w u x → Tape_d M w J c w v y → x = y) : u = v := by
  apply all_bits Z hw py hu hv
  intro n hn k hk
  obtain_dep ⟨c,hc,i,hi,bit⟩ := index.2.2.2 k ((hw.isOrdinal kp).transitive n hn k hk)
  obtain_dep ⟨x,hx,tx⟩ := read_track Z py index c u
  obtain_dep ⟨y,hy,ty⟩ := read_track Z py index c v
  have eq := same c hc x hx y hy tx ty
  subst y
  exact (tx i hi k bit).trans (ty i hi k bit).symm

theoremₛ apply_tracks (ff : fn f P P) (u : M.Domain) :
    ∃ v, M.mem v P ∧ ApplyTracks_d M w P E J f u v := by
  obtain_dep ⟨a,fa,ta⟩ := unpack Z hw py index u
  obtainₛ b,fb,read := ⟪c ∈ E ↦ y ∈ P | ∃ x, entry_sat_l(c,x,a) ∧ entry_sat_l(x,y,f)⟫ using pairs
  case total =>
    intro c hc
    obtain_dep ⟨x,hx,cx⟩ := fa.2.2 c hc
    obtain_dep ⟨y,_,xy⟩ := ff.2.2 x hx
    exact ⟨y,x,cx,xy⟩
  case unique =>
    rintro c _ y z ⟨x,cx,xy⟩ ⟨i,ci,iz⟩
    exact ff.1.2 x y z xy (fa.1.2 c i x ci cx ▸ iz)
  case bound => exact fun _ _ _ ⟨_,_,xy⟩ => ff.output_mem_of_pairMember xy
  obtain_dep ⟨v,hv,tb⟩ := pack Z py index fb
  refine ⟨v,hv,?_⟩
  intro c hc x hx y hy tx ty
  obtain_dep ⟨j,hj,cj⟩ := fb.2.2 c hc
  obtain_dep ⟨_,i,ci,ij⟩ := (read c j).mp cj
  have aeq := track_eq Z hw py index hc (fa.output_mem_of_pairMember ci) hx (ta c hc i ci) tx
  have beq := track_eq Z hw py index hc hj hy (tb c hc j cj) ty
  exact aeq ▸ beq ▸ ij

theoremₛ tracks_unique (ff : fn f P P) (hv : M.mem v P) (hy : M.mem y P)
    (first : ApplyTracks_d M w P E J f u v) (second : ApplyTracks_d M w P E J f u y) : v = y := by
  apply tracks_ext Z hw py index hv hy
  intro c hc a ha b hb ta tb
  obtain_dep ⟨x,hx,tx⟩ := read_track Z py index c u
  exact ff.1.2 x a b (first c hc x hx a ha tx ta) (second c hc x hx b hb tx tb)

theoremₛ tensor (ff : fn f P P) : ∃ h, Tensor_d pairs w P E J f h := by
  obtainₛ h,fh,read := ⟪u ∈ P ↦ v ∈ P | v ∈ P ∧ applyTracks_sat_l(w,P,E,J,f,u,v)⟫ using pairs
  case total => exact fun u _ => apply_tracks Z hw py index ff u
  case unique => exact fun _ _ _ _ a b => tracks_unique Z hw py index ff a.1 b.1 a.2 b.2
  exact ⟨h,fh,fun u v uv => ((read u v).mp uv).2.2⟩

theoremₛ write_tracks (ff : fn f P P) (tens : Tensor_d pairs w P E J f h)
    (hu : M.mem u P) (hv : M.mem v P) (move : ApplyTracks_d M w P E J f u v) :
    ent u v h := by
  obtain_dep ⟨y,hy,uy⟩ := tens.1.2.2 u hu
  exact tracks_unique Z hw py index ff hy hv (tens.2 u y uy) move ▸ uy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
