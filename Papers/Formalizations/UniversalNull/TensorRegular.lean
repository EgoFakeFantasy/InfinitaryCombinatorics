import Formalizations.UniversalNull.TensorTape
import Formalizations.UniversalNull.LaneBound
import Formalizations.UniversalNull.LaneUniform

/-! Coordinatewise prefix motion has a uniform modulus. Away from
finitely many addresses every bit is a copy, locally in the input.
Thus the counting estimate for LocalBits applies unchanged. -/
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
include Z hw index

theoremₛ track_agree (hm : M.mem m w)
    (bound : ∀ c, M.mem c E → ∀ i, M.mem i m → ∀ j, Bit_d M J c i w j → M.mem j n)
    (hc : M.mem c E) (a₀ : Tape_d M w J c w u x) (a₁ : Tape_d M w J c w v y)
    (agree : Agree_d M n u v) : Agree_d M m x y := by
  intro i hi
  have iw := (hw.isOrdinal kp).transitive m hm i hi
  obtain_dep ⟨j,_,ij⟩ := index.1 c hc i iw
  exact (a₀ i iw j ij).symm.trans ((agree j (bound c hc i hi j ij)).trans (a₁ i iw j ij))

include py fe

theoremₛ tensor_uniform (un : RandomInput.Uniform_d M w f) (act : Tensor_d pairs w P E J f h) :
    RandomInput.Uniform_d M w h := by
  apply reads_uniform Z hw
  intro k hk
  obtain_dep ⟨c,hc,i,hi,ik⟩ := index.2.2.2 k hk
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 i hi
  obtain_dep ⟨m,hm,mod⟩ := un n hn
  obtain_dep ⟨l,hl,bound⟩ := tracks_bound Z hw fe index hm
  refine ⟨l,hl,?_⟩
  intro u v a b uv ab ua
  obtain_dep ⟨x,hx,tx⟩ := read_track Z py index c u
  obtain_dep ⟨y,hy,ty⟩ := read_track Z py index c v
  obtain_dep ⟨s,hs,ts⟩ := read_track Z py index c a
  obtain_dep ⟨t,ht,tt⟩ := read_track Z py index c b
  have yt := mod x y s t (act.2 _ _ uv c hc x hx y hy tx ty)
    (act.2 _ _ ab c hc s hs t ht ts tt) (track_agree Z hw index hm bound hc tx ts ua)
  exact (ty i hi k ik).trans ((yt i sn.predecessor_mem).trans (tt i hi k ik).symm)

theoremₛ tensor_local (rule : LocalBits_d M w P f) (act : Tensor_d pairs w P E J f h) :
    LocalBits_d M w P h := by
  obtain_dep ⟨r,hr,d,hd,law⟩ := rule
  obtain_dep ⟨m,hm,bound⟩ := tracks_bound Z hw fe index hr
  obtain_dep ⟨n,hn,ex⟩ := tracks_bound Z hw fe index hd
  refine ⟨m,hm,n,hn,?_⟩
  intro u _ k hk off
  obtain_dep ⟨c,hc,i,hi,ik⟩ := index.2.2.2 k hk
  obtain_dep ⟨x,hx,tx⟩ := read_track Z py index c u
  obtain_dep ⟨j,hj,copy⟩ := law x hx i hi (fun id => off (ex c hc i id k ik))
  obtain_dep ⟨l,hl,jl⟩ := index.1 c hc j hj
  refine ⟨l,hl,?_⟩
  intro a b ab ua
  obtain_dep ⟨s,hs,ts⟩ := read_track Z py index c a
  obtain_dep ⟨t,ht,tt⟩ := read_track Z py index c b
  have eq := copy s t (act.2 _ _ ab c hc s hs t ht ts tt)
    (track_agree Z hw index hr bound hc tx ts ua)
  exact (tt i hi k ik).trans (eq.trans (ts j hj l jl).symm)

theoremₛ tensor_admissible (both : Twin_d pairs w P f g) (a : LocalBits_d M w P f)
    (b : LocalBits_d M w P g) (left : Tensor_d pairs w P E J f h)
    (right : Tensor_d pairs w P E J g r) : Admissible_d pairs w P h r := by
  refine local_admissible Z hw py ⟨left.1,right.1,?_,
    tensor_uniform Z hw py fe index both.2.2.2.1 left,
    tensor_uniform Z hw py fe index both.2.2.2.2 right⟩
    (tensor_local Z hw py fe index a left) (tensor_local Z hw py fe index b right)
  intro x y
  constructor
  · intro xy
    refine write_tracks Z hw py index both.2.1 right (left.1.output_mem_of_pairMember xy)
      (left.1.input_mem_of_pairMember xy) ?_
    exact fun c hc s hs t ht ts tt => (both.2.2.1 t s).mp (left.2 _ _ xy c hc t ht s hs tt ts)
  intro yx
  refine write_tracks Z hw py index both.1 left (right.1.output_mem_of_pairMember yx)
    (right.1.input_mem_of_pairMember yx) ?_
  exact fun c hc s hs t ht ts tt => (both.2.2.1 s t).mpr (right.2 _ _ yx c hc t ht s hs tt ts)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
