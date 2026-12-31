import BlockPreservation
import CheckedInduction

/-! Preservation at limits of uncountable cofinality. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BlockSplitting
variable {w X N b B R D V J F K H G L i y x n j a f g z h k m c Y S P A δ γ α : M.Domain}

/-- If the endpoint function comes from a smaller model, all the new
exceptions lie in the image of one old countable set. The exceptional
family itself need not be in the image. -/
theoremₛ from_endpoints {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    (thin : Thin_d pairs w X) {Y d : N.Domain} (hd : N.mem d (e w))
    (sub : N.MemberSubset Y (e X)) (ff : N.IsSetFunctionFromTo (pairing C) (e f) (e w) (e w))
    (test : ∀ i j, Entry_d N i j (e f) → Uniform_d N d Y i j) :
    N.CardinalLessOrEqual (pairing C) Y (e w) := by
  obtain ⟨c,hc,rfl⟩ := (all w d).mp hd
  have fn := reflect_graph Z C e inj all ff
  obtainₛ S,mem := ⟪x ∈ X | ∀ i j, entry_sat_l(i,j,f) → hits_sat_l(c,x,i,j)⟫
  obtain_dep ⟨g,hg⟩ := thin c hc S (fun x hx => ((mem x).mp hx).1) (by
    intro i hi
    obtain_dep ⟨j,hj,ij⟩ := fn.2.2 i hi
    exact ⟨j,hj,fun x hx => ((mem x).mp hx).2 i j ij⟩)
  refine small_subset C (X := e S) ?_ ⟨e g,image_injection_l e inj all hg⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (all X y).mp (sub y hy)
  refine (image_member_l e inj all).mpr ((mem x).mpr ⟨hx,fun i j ij => ?_⟩)
  exact (hits_iff e inj all).mp (test _ _
    ((image_entry_iff_l e inj all (KP.exists_pair kp) C.1 i j f).mp ij) _ hy)

variable {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "early" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U
local_alias "atRow" => Miller.CheckedAt Z Property w X b

/-- Only the name of the endpoint function needs bounded support.
Read it as a subset of ω × ω and use the corresponding prefix. -/
theoremₛ high (hw : M.IsOmega w) (sys : Row_system_d pairs δ F K b)
    (support : Row_system_supp_d pairs true w F) (pr : Proper_d pairs w D V D)
    (lim : BoundedLimit Z w γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (prev : Miller.Before Z Property w X b F K U γ) : atRow D V U := by
  obtainₛ W,prod := ⟪w × w⟫ using pairs
  have small : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have count := ZF.countable_product_l pairs zf hw small small prod
  obtain_dep ⟨ez,e,chk,all,inj,_,capture⟩ := read_with_cover Z hw count sys support pr lim hd hv gen
  refine ⟨ez,e,chk,?_⟩
  intro c hc Y sub bad
  obtain_dep ⟨f,ff,test⟩ := endpoints ez bad
  have square := image_product_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    e inj all prod
  obtain_dep ⟨α,B,R,r,ha,hb,hr,_,nr,val⟩ := capture f (graph_sub ez square ff)
  have st := sys.stages α B R hb hr
  have link := sys.links α γ B R D V hb hr hd hv (lim.1.1.transitive.memberSubset ha)
  obtain_dep ⟨j,h⟩ := prefix_model Z st.order (sys.stages γ D V hd hv).order link gen
  obtain_dep ⟨i,ci,comm⟩ := prefix_checks Z h sys hb hr e chk
  obtain_dep ⟨g,vg⟩ := name_value_l (R := R) (z := B) (U := cut) nr
  have same := qval_unique_l (h.names g r vg) val
  have old := (checked_iff Z st.base h.zfc i ci).mp (prev α ha B R hb hr)
  rw [← same] at ff test
  rw [← comm w] at ff hc ⊢
  rw [← comm X] at sub
  exact from_endpoints h.zfc ez j h.injective h.full old hc sub ff test

end BlockSplitting

end InfinitaryCombinatorics.CountableSupport
