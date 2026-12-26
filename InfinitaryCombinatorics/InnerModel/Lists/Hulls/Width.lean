import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Pullback

/-! # One row bound for every trace code from a comparison model

The comparison model itself may have size μ. Its Dodd–Jensen shift
basis meets the entire inverse-image class of each reading. Combine
that basis with the input index and use a partial image bound.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


set_predicate TraceRow / traceRow_m (χ s μ ξ T W) in M :=
  ⟪∀ B, B ∈ W ↔ B ⊆ ξ ∧ ∃ l ∈ χ, ∃ z ∈ T, TraceCode(s,μ,ξ,l,B,z)⟫

variable {w χ μ d X U T V ξ s z B S A l : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
  (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)

include hw inf wm reg

theoremₛ trace_basis (ux : M.MemberSubset U X) (size : M.CardinalLessOrEqual I X χ)
    (it : Dj_iterate_d k d X U μ μ T V) (dm : M.mem d μ)
    (sd : M.MemberSubset s d) (cd : M.MemberSubset χ d) (xd : M.MemberSubset ξ d) :
    ∃ S, M.CardinalLessOrEqual I S χ ∧ M.MemberSubset S T ∧
      ∀ l, M.mem l χ → ∀ B, (∃ z, M.mem z T ∧ TraceCode (M := M) s μ ξ l B z) →
        ∃ z, M.mem z S ∧ TraceCode (M := M) s μ ξ l B z := by
  obtain ⟨r⟩ := it.run_l Z
  haveₛ⟨S,sz,st,meet⟩ := r.basis_l C hw wm reg inf ux size
  refine ⟨S,sz,st,?_⟩
  intro l lc B ex
  have ld : M.MemberSubset l d := fun _ h => cd _ (inf.1.1.transitive _ lc _ h)
  have dm' : M.MemberSubset d μ := reg.isCardinal.1.transitive _ dm
  obtainₛ A,read := ⟪z ∈ T | TraceCode(s,μ,ξ,l,B,z)⟫
  have ne : ∃ z, M.mem z A := ex.imp fun z h => (read z).mpr h
  have back g (b : Dj_base_d k μ T V μ T V g) (lo : ∀ z, M.mem z d → Rd_entry_d z z g)
      (fix : ∃ D, Oc_club_d μ D ∧ ∀ i, M.mem i D → Rd_entry_d i i g)
      (x y) (xy : Rd_entry_d x y g) (ya : M.mem y A) : M.mem x A := by
    haveₛ⟨D,cD,fixed⟩ := fix
    have m : Ra_delta_map_d k T T g := ⟨b.inject_l Z,fun {_ _} => b.delta_l Z⟩
    refine (read x).mpr ⟨m.inject.1.input_mem_of_pairMember xy,?_⟩
    exact TraceCode.pull Z m hw wm reg b.trans (b.level.closed_l K₀).1
      (fun _ h => dm' _ (sd _ h)) (fun _ h => dm' _ (ld _ h)) (fun _ h => dm' _ (xd _ h))
      (inf.1.1.mem lc) b.move (fun _ h => lo _ (sd _ h)) (fun _ h => lo _ (ld _ h))
      (fun _ h => lo _ (xd _ h)) cD fixed xy ((read y).mp ya).2
  haveₛ⟨z,zs,za⟩ := meet A (fun _ h => ((read _).mp h).1) ne back
  exact ⟨z,zs,((read z).mp za).2⟩

omit wm reg in
theoremₛ trace_width_of_basis (sz : M.CardinalLessOrEqual I S χ)
    (meet : ∀ l, M.mem l χ → ∀ B, (∃ z, M.mem z T ∧ TraceCode (M := M) s μ ξ l B z) →
      ∃ z, M.mem z S ∧ TraceCode (M := M) s μ ξ l B z) :
    ∃ W, M.CardinalLessOrEqual I W χ ∧ TraceRow (M := M) χ s μ ξ T W := by
  obtainₛ W,read := ⟪B ∈ 𝒫(ξ) | ∃ l ∈ χ, ∃ z ∈ T, TraceCode(s,μ,ξ,l,B,z)⟫
  obtainₛ L,prod := ⟪χ × S⟫ using I
  have ls := ZF.infinite_product_l I Z hw inf (ZF.exists_inclusionInjection Z I (fun _ h => h)) sz prod
  obtainₛ A,u := ⟪L ∪ W⟫
  obtainₛ R,_rel,graph := ⟪v,B ∈ A | ∃ l z, KPair_d(v,l,z) ∧ TraceCode(s,μ,ξ,l,B,z)⟫ using I
  refine ⟨W,ZF.partial_image_l I Z inf.1.1 ls (R := R) ?_ ?_,read⟩
  · intro v _ B D _ _ vb vd
    haveₛ⟨_,_,_,_,tag,h⟩ := (graph v B).mp vb
    haveₛ⟨_,_,_,_,tag',t⟩ := (graph v D).mp vd
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact h.unique Z t
  intro B bw
  haveₛ⟨_,l,lc,ex⟩ := (read B).mp bw
  haveₛ⟨z,zs,code⟩ := meet l lc B ex
  haveₛ⟨v,tag⟩ := I.total l z
  have vl := (prod v).mpr ⟨l,lc,z,zs,tag⟩
  exact ⟨v,vl,(graph v B).mpr ⟨(u v).mpr (.inl vl),(u B).mpr (.inr bw),l,z,tag,code⟩⟩

theoremₛ trace_width (ux : M.MemberSubset U X) (size : M.CardinalLessOrEqual I X χ)
    (it : Dj_iterate_d k d X U μ μ T V) (dm : M.mem d μ)
    (sd : M.MemberSubset s d) (cd : M.MemberSubset χ d) (xd : M.MemberSubset ξ d) :
    ∃ W, M.CardinalLessOrEqual I W χ ∧ TraceRow (M := M) χ s μ ξ T W := by
  haveₛ⟨S,sz,_,meet⟩ := trace_basis C hw inf wm reg ux size it dm sd cd xd
  exact trace_width_of_basis C hw inf sz meet

end InfinitaryCombinatorics.DoddJensen.Guessing
