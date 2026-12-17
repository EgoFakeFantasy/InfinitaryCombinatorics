import StemHit

/-! Two simultaneous witnesses from the union of stem entries. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem
open Localization
variable {ω A T b i s F H n p q t m : M.Domain} {U : M.Domain → Prop} {C R : BinarySchema 1}

theoremₛ infinite_omega (hw : M.IsOmega ω) : InfiniteReal_d M ω ω := by
  refine ⟨fun _ h => h,fun n hn => ?_⟩
  obtain_dep ⟨m,sm,hm⟩ := hw.1.2 n hn
  exact ⟨m,hm,sm.predecessor_mem⟩

include Z in
theoremₛ two_colors (hw : M.IsOmega ω) :
    ∃ Y W, InfiniteReal_d M ω Y ∧ InfiniteReal_d M ω W ∧ ∀ a, M.mem a W → ¬ M.mem a Y := by
  obtain_dep ⟨f,ff,pick⟩ := later_point Z (infinite_omega hw)
  obtain_dep ⟨g,fg,comp⟩ := ZF.exists_compositionFunction zf pairs ff ff
  obtain_dep ⟨Y,sub,split⟩ := cutter Z hw fg
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  have cut := split f ω ff ⟨o,ho,fun i _ _ x y ix iy => by
    obtain_dep ⟨_,a,ia,ay⟩ := (comp i y).mp iy
    exact (ff.1.2 i a x ia ix) ▸ (pick a y ay).1⟩ pick
  obtainₛ W, law := ⟪a ∈ ω | a ∉ Y⟫
  refine ⟨Y,W,⟨sub,fun i hi => ?_⟩,⟨fun a ha => ((law a).mp ha).1,fun i hi => ?_⟩,
    fun a ha => ((law a).mp ha).2⟩
  · obtain_dep ⟨a,_,ia,ay⟩ := (cut i hi).1
    exact ⟨a,ay,ia⟩
  obtain_dep ⟨a,ha,ia,ay⟩ := (cut i hi).2
  exact ⟨a,(law a).mpr ⟨ha,ay⟩,ia⟩

theoremₛ sequence_in (pos : Order_d C R pairs ω A T b) (side : HighSide pairs C R ω)
    (gen : Generic_d M A T A U) (hp : U p) (ps : KPair_d M p s F) : Sequence pairs ω s := by
  obtain_dep ⟨_,_,mem,_⟩ := pos
  obtain_dep ⟨_,t,G,pt,ok⟩ := (mem p).mp (gen.proper p hp).1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps pt
  exact (side _ _ ok).1

theoremₛ high_total (hw : M.IsOmega ω) (pos : Order_d C R pairs ω A T b)
    (side : HighSide pairs C R ω) (gen : Generic_d M A T A U)
    (hi : M.mem i ω) : ∃ a, Cell M U i a := by
  obtainₛ f,ff := ⟪idₛ(ω)⟫ using pairs
  have inf := infinite_omega hw
  obtain_dep ⟨k,_,_,_,ik,⟨p,s,F,hp,ps,ka⟩,_⟩ := hit Z hw pos side gen inf inf ff.1.1 hi
  obtain_dep ⟨n,hn,fn⟩ := sequence_in Z pos side gen hp ps
  obtain_dep ⟨a,ia⟩ := (fn.2.1 i).mp (((hw.isOrdinal kp).mem hn).transitive k
    (fn.input_mem_of_pairMember ka) i ik)
  exact ⟨a,p,s,F,hp,ps,ia⟩

/-- The same generic function escapes all old bounds and its inverse
image of one color splits every old infinite subset of ω. -/
theoremₛ adds_pair {N : Structure.{u}} (nz : N.Models ZFC) (hw : M.IsOmega ω)
    (pos : Order_d C R pairs ω A T b) (side : HighSide pairs C R ω)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun p => N.mem (j p) H)) :
    let I := kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l nz)))
    ∃ g S, N.IsSetFunctionFromTo I g (j ω) (j ω) ∧ N.MemberSubset S (j ω) ∧
      (∀ f, M.IsSetFunctionFromTo pairs f ω ω → ¬ LeStar N (j ω) g (j f)) ∧
      ∀ X, InfiniteReal_d M ω X → Split_d N (j ω) (j X) S := by
  intro I
  obtain_dep ⟨g,fn,read⟩ := slot_graph Z nz pos j inj full sub gen
    (fun _ _ _ hp ps => sequence_in Z pos side gen hp ps) (fun _ => high_total Z hw pos side gen)
  obtain_dep ⟨Y,W,y,w,dis⟩ := two_colors Z hw
  have mem {a b} : N.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj full
  have edge {i a} (hi : M.mem i ω) (h : Cell M (fun p => N.mem (j p) H) i a) :
      Entry_d N (j i) (j a) g := (read (j i) (j a)).mpr ⟨mem.mpr hi,slot_image Z nz j inj full h⟩
  let B := j Y
  let v := j ω
  obtainₛ S, law := ⟪i ∈ v | ∃ a ∈ B, entry_sat_l(i,a,g)⟫
  refine ⟨g,S,fn,fun i hi => ((law i).mp hi).1,?_,?_⟩
  · rintro f ff ⟨u,hu,le⟩
    obtain ⟨n,hn,rfl⟩ := (full ω u).mp hu
    obtain_dep ⟨i,a,x,hi,ni,ia,_,ix,xa⟩ := hit Z hw pos side gen (infinite_omega hw) y ff hn
    have old := (image_entry_iff_l j inj full (KP.exists_pair kp) nz.1 i x f).mp ix
    rcases le _ (mem.mpr hi) (mem.mpr ni) _ _ (edge hi ia) old with eq | lt
    · exact KP.mem_irrefl_d kp x (inj eq ▸ xa)
    exact KP.mem_irrefl_d kp x (((hw.isOrdinal kp).mem (ff.output_mem_of_pairMember ix)).transitive
      a (mem.mp lt) x xa)
  intro X big u hu
  obtain ⟨n,hn,rfl⟩ := (full ω u).mp hu
  obtainₛ f,ff := ⟪idₛ(ω)⟫ using pairs
  constructor
  · obtain_dep ⟨i,a,_,ix,ni,ia,ay,_⟩ := hit Z hw pos side gen big y ff.1.1 hn
    exact ⟨j i,mem.mpr ix,mem.mpr ni,(law (j i)).mpr
      ⟨mem.mpr (big.1 i ix),j a,mem.mpr ay,edge (big.1 i ix) ia⟩⟩
  obtain_dep ⟨i,a,_,ix,ni,ia,aw,_⟩ := hit Z hw pos side gen big w ff.1.1 hn
  refine ⟨j i,mem.mpr ix,mem.mpr ni,fun h => ?_⟩
  obtain_dep ⟨_,t,ty,it⟩ := (law (j i)).mp h
  have eq := fn.1.2 (j i) t (j a) it (edge (big.1 i ix) ia)
  exact dis a aw (mem.mp (eq ▸ ty))

end Stem

end InfinitaryCombinatorics.CountableSupport
