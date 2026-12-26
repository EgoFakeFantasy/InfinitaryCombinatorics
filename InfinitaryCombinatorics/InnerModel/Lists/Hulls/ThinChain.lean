import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinStep
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Parameter
import YesMetaZFC.SetTheory.CountableChain
import YesMetaZFC.SetTheory.IndexedChoice

/-! # Iteration along the internal natural numbers

Choice and the chain live in the object model. We never identify its omega
with Lean's natural numbers.
用模型内的依赖选择迭代小包络，不要求模型的自然数标准。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

open scoped YesMetaZFC.Tactic.Slim

variable (hw : M.IsOmega w)
include C hw

theoremₛ thin_sequence (small : Ra_small_d k χ X D)
    (step : ∀ B, Ra_small_d k χ X B →
      ∃ R, Ra_small_d k χ X R ∧ ThinStep (M := M) G B R) :
    ∃ S f, M.IsSetFunctionFromTo I f w S ∧ (∀ B, M.mem B S → Ra_small_d k χ X B) ∧
      (∃ n, Rd_entry_d n D f) ∧ Cc_increasing_d I f ∧
      ∀ i B, Rd_entry_d i B f → ∃ j R, Rd_entry_d j R f ∧ ThinStep (M := M) G B R := by
  obtainₛ S,read := ⟪B ∈ X | Ra_small_d(χ,X,B)⟫
  have ok B (bs : M.mem B S) : Ra_small_d k χ X B := ((read B).mp bs).2
  let φ : UnarySchema 3 := ⟨closedₛ set! (R B i G) ⟪⌜thinStep_m⌝ₚ(G,B,R)⟫⟩
  let e : Env M 1 := ⟨fun _ => G,fun _ => X⟩
  have sat i B R : φ.denote ((e.push i).push B) R ↔ ThinStep (M := M) G B R :=
    readₛ thinStep_sat_l Z.1 (hKP := k) ..
  haveₛ⟨f,fn,start,next⟩ := ZFC.indexed_choice_l I C φ e hw
    ((read D).mpr ⟨small.1,small⟩) (by
      intro i B _ bs
      haveₛ⟨R,r,h⟩ := step B (ok B bs)
      exact ⟨R,(read R).mpr ⟨r.1,r⟩,(sat i B R).mpr h⟩)
  haveₛ⟨z,hz,zw⟩ := hw.1.1
  refine ⟨S,f,fn,ok,⟨z,start z hz⟩,ZF.cc_increasing_of_successor_l I Z hw fn ?_,?_⟩
  · exact fun i j B R ij ib jr => ((sat i B R).mp (next i j B R ij ib jr)).1
  · intro i B ib
    haveₛ⟨j,ij,jw⟩ := hw.1.2 i (fn.input_mem_of_pairMember ib)
    haveₛ⟨R,_,jr⟩ := fn.2.2 j jw
    exact ⟨j,R,jr,(sat i B R).mp (next i j B R ij ib jr)⟩

theoremₛ thin_union (tx : M.TransitiveSet X) (fn : M.IsSetFunctionFromTo I f w S)
    (ok : ∀ B, M.mem B S → Ra_small_d k χ X B)
    (start : ∃ n, Rd_entry_d n D f) (inc : Cc_increasing_d I f)
    (next : ∀ i B, Rd_entry_d i B f → ∃ j R, Rd_entry_d j R f ∧ ThinStep (M := M) G B R) :
    ∃ H, Ra_tclosed_d X G H ∧ M.MemberSubset D H ∧
      ∀ x, M.mem x H → ∃ i B, Rd_entry_d i B f ∧ M.mem x B := by
  have sub {i B} (ib : Rd_entry_d i B f) :=
    tx B (ok B (fn.output_mem_of_pairMember ib)).1
  obtainₛ H,read := ⟪x ∈ X | ∃ i B, rd_entry0_sat_l(i,B,f) ∧ x ∈ B⟫
  have get x (xh : M.mem x H) : ∃ i B, Rd_entry_d i B f ∧ M.mem x B := ((read x).mp xh).2
  have put {i B x} (ib : Rd_entry_d i B f) (xb : M.mem x B) : M.mem x H :=
    (read x).mpr ⟨sub ib x xb,i,B,ib,xb⟩
  have up {i j B R} (ib : Rd_entry_d i B f) (jr : Rd_entry_d j R f) :
      ∃ t U, Rd_entry_d t U f ∧ M.MemberSubset B U ∧ M.MemberSubset R U := by
    rcases (hw.isOrdinal k).compare_eq_l Z.1 (fn.input_mem_of_pairMember ib)
        (fn.input_mem_of_pairMember jr) with eq | ij | ji
    · subst j
      obtain rfl := fn.1.2 i B R ib jr
      exact ⟨i,B,ib,fun _ h => h,fun _ h => h⟩
    · exact ⟨j,R,jr,inc i j B R ij ib jr,fun _ h => h⟩
    exact ⟨i,B,ib,fun _ h => h,inc j i R B ji jr ib⟩
  haveₛ⟨n,nd⟩ := start
  refine ⟨H,⟨fun x xh => ((read x).mp xh).1,?_,?_⟩,fun _ xd => put nd xd,get⟩
  · intro op x y z xh yh zh a val
    haveₛ⟨i,B,ib,xb⟩ := get x xh
    haveₛ⟨j,R,jr,yr⟩ := get y yh
    haveₛ⟨l,T,lt,zt⟩ := get z zh
    haveₛ⟨m,U,mu,bu,ru⟩ := up ib jr
    haveₛ⟨t,V,tv,uv,tv'⟩ := up mu lt
    haveₛ⟨_,W,qw,step⟩ := next t V tv
    exact put qw (step.2.1 a ⟨op,x,y,z,uv _ (bu _ xb),uv _ (ru _ yr),tv' _ zt,val⟩)
  · intro x xh y xy
    haveₛ⟨i,B,ib,xb⟩ := get x xh
    haveₛ⟨_,R,jr,step⟩ := next i B ib
    exact put jr (step.2.2 x xb y xy)

end InfinitaryCombinatorics.DoddJensen.Guessing
