import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Compression

/-! # A single countable set of seeds for all unavoidable low outputs

Use the ambient iteration only to implement each support shift. The
same block works for every output below the root and neither its range
nor the enumeration is required to belong to the Jensen level.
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

variable {U₀ X₀ P g : M.Domain}

theoremₛ controlled_seeds (hw : M.IsOmega w) (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (run : Dj_high_run_m k d X₀ U₀ μ T V) (data : WindowData k X G F s μ p l)
    (dm : M.mem δ μ) (control : ShiftControl k X G F s p l run.N μ β δ) :
    ∃ D K, M.MemberSubset D μ ∧ M.CardinalLessOrEqual I D w ∧
      WindowHull (M := M) X G F s D p l K ∧
      ∀ x, M.mem x β → Unavoidable (M := M) X G F s μ p l x → M.mem x K := by
  haveₛ⟨i,B,im,di,lim,small,part⟩ := oc_shift_block_l I Z hw wm reg dm
  have sub : M.MemberSubset B μ := fun _ h => reg.isCardinal.1.transitive _ im _ (((part _).mp h).1)
  haveₛ⟨K,D,code,kd⟩ := column_exists Z data run.column sub
  have ds := code.size_l I Z (fn0_function_l k run.column) sub (hw.isOrdinal k) small
  have dx : M.MemberSubset D μ := by
    intro y yd
    haveₛ⟨_,_,ay⟩ := (code _).mp yd
    exact (run.column.bound_l ay).2
  refine ⟨D,K,dx,ds,kd,?_⟩
  obtainₛ A,tail := ⟪a ∈ μ | a ∉ δ⟫
  haveₛ⟨E,ce,r⟩ := run.tail_club_l Z dm
  have cols : Ev_image_d I run.N A E := by
    intro y
    rw [r y]
    exact exists_congr fun a => ⟨fun h => ⟨(tail a).mpr ⟨(run.column.bound_l h.2).1,h.1⟩,h.2⟩,
      fun h => ⟨((tail a).mp h.1).2,h.2⟩⟩
  haveₛ⟨H,h⟩ := (data.restrictSeeds Z ce.1.1).window Z (fun _ e => e : M.MemberSubset l l)
  intro x xb force
  refine compress_column Z data run.column hw reg im di lim tail part ?_
    ⟨E,cols,h⟩ ⟨D,code,kd⟩ (force E ce H h)
  intro a b f da gap
  haveₛ⟨j,_,map,low,_,_,moves⟩ := control a b f da gap
  exact ⟨j,map,low _ xb,moves⟩

theoremₛ countable_seeds (hw : M.IsOmega w) (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (ux : M.MemberSubset U₀ X₀) (it : Dj_iterate_d k d X₀ U₀ μ μ T V)
    (data : WindowData k X G F s μ p l) (xt : M.mem X T) (gt : M.mem G T)
    (ft : M.mem F T) (pt : M.mem p T) (sd : M.MemberSubset s d)
    (ld : M.MemberSubset l d) (bd : M.MemberSubset β d) (bm : M.MemberSubset β μ) :
    ∃ D K, M.MemberSubset D μ ∧ M.CardinalLessOrEqual I D w ∧
      WindowHull (M := M) X G F s D p l K ∧
      ∀ x, M.mem x β → Unavoidable (M := M) X G F s μ p l x → M.mem x K := by
  obtain ⟨run⟩ := it.run_l Z
  haveₛ⟨δ,dm,control⟩ := packed_control C hw wm reg run ux data xt gt ft pt sd ld bd bm
  exact controlled_seeds C hw wm reg run data dm control

end InfinitaryCombinatorics.DoddJensen.Guessing
