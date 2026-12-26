import InfinitaryCombinatorics.InnerModel.Guessing.CCC.Basic
import InfinitaryCombinatorics.InnerModel.Guessing.CCC.Flatten
import InfinitaryCombinatorics.InnerModel.Guessing.CCC.Gather

/-! # One simultaneous ground cover of a new sequence

The ccc function-cover theorem bounds all coordinates of a single
name for the flattened graph. Its values can be new sets in the
extension only before flattening. Each coordinate read afterwards
is an old ordinal.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {B R z b w κ μ d t : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (C : M.Models ZFC) (g : Generic_d M B R z U)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "E" => extension_l M Z B R z U
local_alias "D" => preserves_zfc_l O C g
local_alias "W" => ZFC.models_zf_l D
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (hw : M.IsOmega w) (hc : Ccc_d M I w B R z) (hb : U b) (j : Ground M E)
variable (check : ∀ a s, Check_d M b a s → Qval_d M B R z U s (j.val a))
include O C g hw hc hb j check

theoremₛ cover_sequence (wm : M.MemberSubset w μ) {F : (E).Domain}
    (seq : Sequence J (j.val w) (j.val μ) F) :
    ∃ D₀, Sequence I w μ D₀ ∧ ∀ i T, M.PairMember I i T D₀ →
      ∀ X, (E).PairMember J (j.val i) X F → (E).MemberSubset X (j.val T) := by
  obtainₛ P, product := ⟪μ × w⟫ using I via Z
  have productE : (E).IsCartesianProduct J (j.val P) (j.val μ) (j.val w) :=
    image_product_l j.val j.inj j.full product
  obtain_dep ⟨f,fn,all⟩ := flatten D productE seq
  obtain_dep ⟨Q,K,pow,kn,cover⟩ := ccc_fn_cover_l O C g hc hb j.val j.inj j.full check
    (fn0_of_function_l l fn)
  have kfn := fn0_function_l k kn
  obtain_dep ⟨D₀,ground,rows⟩ := gather C hw wm product pow kfn (fun p A pa =>
    (cover p A (kfn.input_mem_of_pairMember pa) pa).1)
  obtain_dep ⟨_,dn⟩ := ground.1
  refine ⟨D₀,ground,?_⟩
  intro i T it X ix x m
  obtain_dep ⟨a,aw,read⟩ := all _ _ ix x m
  obtain_dep ⟨n,nw,rfl⟩ := (j.full w a).mp aw
  obtain_dep ⟨p,code⟩ := I.total i n
  have pp := (product p).mpr ⟨i,dn.input_mem_of_pairMember it,n,nw,code⟩
  obtain_dep ⟨A,_,pa⟩ := kfn.2.2 p pp
  have xa := (cover p A pp pa).2 x (read (j.val p) (image_kpair_l j.val j.full code))
  exact (j.subset.mpr ((rows i T it).2 n nw A ⟨p,code,pa⟩)) x xa

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
