import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PowerCopy

/-! # Registering a copy from either pair of operations

Only the inverse image of the window and its two operation graphs are
recorded. The row is fixed before either of these is chosen.
两种相邻操作共用同一登记证明。行先选定，再取窗口及两图的逆像。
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

variable {ν' η θ σ γ α τ ρ : M.Domain}
variable (site : PowerSite k w χ β s i A X)
include C site

theoremₛ PowerCopy.register (col : PowerCopy k X A β U N b j ξ)
    (ox : M.IsOrdinal ξ) (cx : M.mem χ ξ) (ol : M.IsOrdinal l) (lc : M.mem l χ)
    (row : Accepts I χ χ A s ξ O)
    (right : WindowData k X G F s χ p l)
    (trace : WindowTrace (M := M) X G F s χ p ξ l Y)
    (step : Ja_step_d A N W) (gw : M.mem G' W) (fw : M.mem F' W)
    (fg : M.IsSetFunctionFromTo I G' N N) (ff : M.IsSetFunctionFromTo I F' N N)
    (qn : M.mem q N) (m : WindowMap k N G' F' s q X G F p l j) :
    M.mem Y O := by
  haveₛ⟨t,T,ot,lt,⟨f,ft,fn,onto⟩,accept⟩ := row
  have bt := col.below C site ox cx ot lt ft fn onto
  have sub := ox.transitive χ cx
  have cc := col.fixed _ cx
  have cn := col.map.inject.1.input_mem_of_pairMember cc
  have tn := ja_value_trans_l K₀ col.level
  have sn : M.MemberSubset s N := fun x xs =>
    ((site.succ _).mp xs).elim (tn _ cn x) (fun eq => (Z.1.eq_of_same_members _ _ eq).symm ▸ cn)
  have left : WindowData k N G' F' s χ q l :=
    ⟨(ja_value_closed_l K₀ col.ordinal col.level).1,fg,ff,sn,tn _ cn,qn,
      fun _ h => tn _ cn _ (site.limit.1.transitive l lc _ h)⟩
  have same x (xc : M.mem x χ) := col.fixed _ (sub x xc)
  have tr := (m.trace Z left right ol
    (fun x h => ⟨x,h,same x h⟩) (fun x h => ⟨x,h,same x h⟩) col.fixed).mpr trace
  have stable : StableTail (M := M) N G' F' s q l χ ξ χ :=
    fixed_seed site.limit (site.low C)
  have code := (stable.trace C left (fun _ h => h) ol (fun _ h => h)).mp tr
  have inc : M.MemberSubset W T := fun x h =>
    (ja_value_equation_l K₀ lt x).mpr ⟨b,bt,N,col.level,W,step,h⟩
  have nt := ja_value_mem_l K₀ bt col.level lt
  haveₛ⟨z,zt,pack⟩ := pack_window Z (ja_value_closed_l K₀ ot lt).1 nt
    (inc _ gw) (inc _ fw) (ja_value_trans_l K₀ lt _ nt _ qn)
  exact accept Y (fun _ h => ((trace _).mp h).1) l lc z zt
    ⟨N,G',F',q,pack,left.closed,left.seeds,qn,fn0_of_function_l k fg,fn0_of_function_l k ff,code⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
