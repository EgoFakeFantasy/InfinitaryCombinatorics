import RandomForceReply
import RandomPositive
import ChartGeneric

/-! Reading the factor reply against every generic filter through the master. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable {π : M.Domain}

/-- A column may depend on the generic. Its choice is made after
meeting a definable dense set, and works throughout this filter. -/
theoremₛ read_cone (gen : Generic_d M A T A Ω)
    (gs : Ω s) (dec : Decisions_d M w A T H)
    (safe : ∀ r, M.mem r A → ent r s T → ∃ u, M.mem u A ∧ ent u r T ∧
      ∃ j, M.mem j w ∧ ∀ d, M.mem d A → ent d u T → Miss_d pairs w E J x k j H d) :
    ∃ j, M.mem j w ∧ ∀ p, Ω p → Miss_d pairs w E J x k j H p := by
  obtainₛ Y,cut := ⟪u ∈ A | ∃ j ∈ w, ∀ d ∈ A, entry_sat_l(d,u,T) →
    RandomCode.miss_sat_l(w,E,J,x,k,j,H,d)⟫ using pairs
  obtain_dep ⟨u,gu,hy⟩ := gen.meets s gs Y (by
    intro r hr
    obtain_dep ⟨u,hu,ur,hit⟩ := safe r hr.1 hr.2.2
    exact ⟨u,⟨hu,fun eq => KP.mem_irrefl_d kp A (eq ▸ hu),ur⟩,(cut u).mpr ⟨hu,hit⟩⟩)
  obtain_dep ⟨_,j,hj,cone⟩ := (cut u).mp hy
  exact ⟨j,hj,misses_of_cone Z dec gen gu cone⟩

/-- The suffix chart reflects membership in the original generic
and carries all old marks. Read the selected trial and the dense
part of the reply through that same chart. -/
theoremₛ outcome {L : Structure.{u}} (z : L.Models ZFC) (e : M.Domain → L.Domain)
    (all : ∀ a y, L.mem y (e a) ↔ ∃ p, M.mem p a ∧ e p = y) (inj : Function.Injective e)
    (hw : M.IsOmega w) (nat : L.IsOmega (e w)) (alpha : Alphabet_d pairs w E)
    (gen : Generic_d M D V D Ω) {P S f Y F s : L.Domain} {G : L.Domain → Prop}
    (over : Generic_d L P S P G) (gs : G s)
    (cover : ∀ d, M.mem d D → (Ω d ↔ ∃ v, Entry_d L (e d) v f ∧ G v))
    (lift : ∀ H, M.mem H N → M.mem H Q → L.mem (e H) Y)
    (ans : Reply_d (pairing z) (e w) (e D) (e Q) (e E) (e J) f P S Y (e x) F s) :
    (∃ n p H l, M.mem n w ∧ Ω p ∧ M.mem H Q ∧ M.mem l w ∧
      Trial M e F n p H l ∧ ∀ q, Ω q → Window_d pairs E J x n w l H q) ∧
    ∀ H, M.mem H N → M.mem H Q → Misses pairs w E J x H Ω := by
  have im {p D} : L.mem (e p) (e D) ↔ M.mem p D := image_member_l e inj all
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) z.1
  have pull {H i j} {K : L.Domain} (ret : Retains_d L (e D) f (e H) K)
      (safe : ∀ v, G v → Miss_d (pairing z) (e w) (e E) (e J) (e x) (e i) (e j) K v) :
      ∀ p, Ω p → Miss_d pairs w E J x i j H p := by
    intro p gp a ha ai aj b hit lit
    have hp := (gen.proper p gp).1
    obtain_dep ⟨v,pv,gv⟩ := (cover p hp).mp gp
    exact safe v gv (e a) (im.mpr ha) (fun h => ai (im.mp h)) ((edge a j J).mp aj)
      _ (ret _ (im.mpr hp) v pv _ _ (Bounding.mark_image e all hit))
      ((lit_iff Z z e inj all hw nat alpha ha).mpr lit)
  obtain_dep ⟨n,hn,chosen,safe⟩ := ans
  obtain ⟨k,hk,rfl⟩ := (all w n).mp hn
  constructor
  · obtain_dep ⟨p,hp,H,hq,l,hl,atK,v,hv,pv,sv,K,dec,ret,keep⟩ := chosen
    obtain ⟨p',hp',rfl⟩ := (all D p).mp hp
    obtain ⟨H',hq',rfl⟩ := (all Q H).mp hq
    obtain ⟨l',hl',rfl⟩ := (all w l).mp hl
    refine ⟨k,p',H',l',hk,(cover p' hp').mpr ⟨v,pv,over.upward s v gs hv sv⟩,
      hq',hl',(at_iff Z z e all F k p' H' l').mp atK,?_⟩
    intro q gq j hj
    exact pull (i := k) (j := j) ret (misses_of_cone z dec over gs
      (fun r hr rs => keep r hr rs _ (im.mpr hj))) q gq
  intro H hn hq
  obtain_dep ⟨K,dec,ret,cone⟩ := safe _ (lift H hn hq) (im.mpr hq)
  obtain_dep ⟨j,hj,miss⟩ := read_cone z over gs dec cone
  obtain ⟨j',hj',rfl⟩ := (all w j).mp hj
  exact ⟨j',hj',k,hk,pull ret miss⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
