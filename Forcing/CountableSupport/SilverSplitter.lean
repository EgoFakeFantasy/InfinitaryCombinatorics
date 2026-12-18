import SilverDecisions

/-! The parity transform of a Silver real splits every old infinite subset of ω. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Silver
open BinaryTree YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T true

variable (M : Structure.{u}) in
set_predicate Chosen_d / chosen_m (R H k) in M :=
  ⟪∃ p ∈ H, entry_sat_l(k,p,R)⟫

/-- Use even initial segments of the generic branch. The name is an
old relation on indices and conditions. Its value can be formed in
any further extension containing the image of the filter. -/
theoremₛ splitter {N : Structure.{u}} (zfc : N.Models ZFC)
    (hw : M.IsOmega w) (pos : poset)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    {H : N.Domain} (sub : N.MemberSubset H (e A))
    (gen : Generic_d M A T A (fun q => N.mem (e q) H)) :
    ∃ Y, N.MemberSubset Y (e w) ∧
      ∀ X, InfiniteReal_d M w X → Split_d N (e w) (e X) Y := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨one,succ,_⟩ := hw.1.2 o ho
  obtainₛ W,un := ⟪w ∪ A⟫
  obtainₛ R,graph,law := ⟪k,p ∈ W | tag_sat_l(w,B,o,k,p)⟫ using pairs
  let ρ := ((Definable.nilEnv H).push (e R)).push H
  let φ : UnarySchema 2 := { code := closedₛ chosen_m (.bound 2) (.bound 1) .newest }
  have read x : φ.denote ρ x ↔ Chosen_d N (e R) H x :=
    readₛ chosen_sat_l N zfc.1 (ρ.push x) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨Y,ys⟩ := ZF.separation_exists_d (ZFC.models_zf_l zfc) φ ρ (e w)
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) zfc.1
  refine ⟨Y,fun x hx => ((ys x).mp hx).1,?_⟩
  intro X inf a ha
  obtain ⟨n,hn,rfl⟩ := (full w a).mp ha
  obtain_dep ⟨p,hp,i,hi,ni,even⟩ := decide_late Z hw pos gen inf hn o
  obtain_dep ⟨q,hq,j,hj,nj,odd⟩ := decide_late Z hw pos gen inf hn one
  have iw := inf.1 i hi
  have ip := (law i p).mpr ⟨(un i).mpr (.inl iw),(un p).mpr (.inr (gen.proper p hp).1),even⟩
  refine ⟨⟨e i,mem.mpr hi,mem.mpr ni,(ys _).mpr ⟨mem.mpr iw,
    (read _).mpr ⟨e p,hp,(edge i p R).mp ip⟩⟩⟩,e j,mem.mpr hj,mem.mpr nj,?_⟩
  intro bad
  obtain_dep ⟨b,hb,jb⟩ := (read _).mp ((ys _).mp bad).2
  obtain ⟨s,hs,rfl⟩ := (full A b).mp (sub b hb)
  obtain_dep ⟨r,hr,rq,rs⟩ := gen.directed q s hq hb
  obtain ⟨ar,_,rq'⟩ := (pos.edge r q).mp rq
  have clash := agree Z hw pos (inf.1 j hj) ar rq' ((pos.edge r s).mp rs).2.2 odd
    ((law j s).mp ((edge j s R).mpr jb)).2.2
  exact clash.mpr empty o succ.predecessor_mem

end Silver
end InfinitaryCombinatorics.CountableSupport
