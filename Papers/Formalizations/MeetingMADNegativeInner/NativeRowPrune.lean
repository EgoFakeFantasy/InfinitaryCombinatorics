import Formalizations.MeetingMADNegativeInner.NativeFusionComplete
import Formalizations.MeetingMADNegativeInner.NativePacketCone

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketRowCut_d / packetRowCut_m (w T s F x) in M using I :=
  ⟪∀ y ∈ T, ∀ z ∈ T, s ⊆ y → z ⊆ x →
    ∀ a, fseq_end_sat_l(w,z,y,a) → ∃ R, entry_sat_l(y,R,F) ∧ a ∈ R⟫

variable {w A U K D S T s F P : M.Domain}

theoremₛ native_child_strict {x y a}
    (space : Fseq_space_d pairs w D S)
    (xs : M.mem x S) (ys : M.mem y S) (ext : Fseq_end_d pairs w y x a) :
    ¬ M.MemberSubset y x := by
  intro yx
  obtain_dep ⟨i,hi,fx⟩ := (space x).mp xs
  obtain_dep ⟨j,hj,fy⟩ := (space y).mp ys
  obtain_dep ⟨l,m,en⟩ := ext
  have em := en.prefix_sequence.2.2.2.eq Z.1 fx.2.1
  subst m
  have el := fy.2.1.eq Z.1 en.source.2.2.2
  subst l
  exact KP.mem_irrefl_d kp i ((native_domain_subset Z fy fx yx) i en.length_successor.predecessor_mem)

theoremₛ native_prune_rows
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (fn : ∃ X, M.IsSetFunctionFromTo pairs F X P)
    (chosen : ∀ x, M.mem x T → M.MemberSubset s x →
      ∃ R, Entry_d M x R F ∧ M.MemberSubset R D ∧
        ∀ a, M.mem a R → ∃ y, M.mem y T ∧ Fseq_end_d pairs w y x a) :
    ∃ Q, Tree_d (M := M) S Q ∧ M.MemberSubset Q T ∧ M.mem s Q ∧
      (∀ x, M.mem x Q ↔ M.mem x T ∧ PacketRowCut_d pairs w T s F x) ∧
      ∀ x, M.mem x Q → M.MemberSubset s x →
        ∃ R, Entry_d M x R F ∧ PacketSuccRow_d pairs w D Q x R := by
  obtain_dep ⟨X,fnF⟩ := fn
  obtainₛ Q,cut := ⟪x ∈ T | packetRowCut_sat_l(w,T,s,F,x)⟫ using pairs
  have sub : M.MemberSubset Q T := fun x xq => ((cut x).mp xq).1
  have qt : Tree_d (M := M) S Q := by
    refine ⟨fun x xq => tree.1.1 x (sub x xq),?_⟩
    intro x xq v vs vx
    exact (cut v).mpr ⟨tree.1.2 x (sub x xq) v vs vx,
      fun y yt z zt sy zv a ext => ((cut x).mp xq).2 y yt z zt sy
        (fun p hp => vx p (zv p hp)) a ext⟩
  have sq : M.mem s Q := by
    refine (cut s).mpr ⟨tree.2.1,?_⟩
    intro y yt z zt sy zs a ext
    exact (native_child_strict Z space (tree.1.1 y yt) (tree.1.1 z zt) ext
      (fun p hp => sy p (zs p hp))).elim
  refine ⟨Q,qt,sub,sq,cut,?_⟩
  intro x xq sx
  obtain_dep ⟨R,xR,RD,children⟩ := chosen x (sub x xq) sx
  refine ⟨R,xR,?_⟩
  intro a
  constructor
  · intro ar
    obtain_dep ⟨u,ut,ext⟩ := children a ar
    refine ⟨RD a ar,u,(cut u).mpr ⟨ut,?_⟩,ext⟩
    intro y yt z zt sy zu b end'
    by_cases zx : M.MemberSubset z x
    · exact ((cut x).mp xq).2 y yt z zt sy zx b end'
    have uz := native_child_contains Z hw space (tree.1.1 z zt) ext zx (Or.inl zu)
    have ez := Z.1.eq_of_same_members z u (fun p => ⟨zu p,uz p⟩)
    subst z
    obtain ⟨ey,eb⟩ := fseq_end_unique_l pairs Z.1 end' ext
    subst y
    subst b
    exact ⟨R,xR,ar⟩
  rintro ⟨ad,u,uq,ext⟩
  obtain_dep ⟨R',xR',ar⟩ := ((cut u).mp uq).2 x (sub x xq) u (sub u uq)
    sx (fun _ h => h) a ext
  exact (fnF.1.2 x R' R xR' xR) ▸ ar

/-- Same-minimum simultaneous row refinement is a genuine condition;
no new budget charge is incurred. -/
theoremₛ native_prune_rows_same
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (fn : ∃ X, M.IsSetFunctionFromTo pairs F X P)
    (chosen : ∀ x, M.mem x T → M.MemberSubset s x →
      ∃ R, Entry_d M x R F ∧ M.MemberSubset R D ∧
        ∀ a, M.mem a R → ∃ y, M.mem y T ∧ Fseq_end_d pairs w y x a)
    (same : ∀ x R, M.mem x T → M.MemberSubset s x → Entry_d M x R F →
      ∀ i k r R₀, M.mem i w → M.IsSetFunctionFromTo pairs x i D →
        Entry_d M i k K → PacketSuccRow_d pairs w D T x R₀ →
          PacketRow_d pairs w k R₀ → MinRich_d pairs w A U k r R₀ →
            PacketRow_d pairs w k R ∧ MinRich_d pairs w A U k r R) :
    ∃ Q, BudgetTree_d pairs w A U K D S Q s ∧ M.MemberSubset Q T ∧
      ∀ x, M.mem x Q → M.MemberSubset s x →
        ∃ R, Entry_d M x R F ∧ PacketSuccRow_d pairs w D Q x R := by
  obtain_dep ⟨Q,qt,sub,sq,_,rows⟩ := native_prune_rows Z hw space tree fn chosen
  have rank x (xq : M.mem x Q) (sx : M.MemberSubset s x) r
      (old : PacketRank_d pairs w A U K D T x r) :
      PacketRank_d pairs w A U K D Q x r := by
    obtain_dep ⟨i,hi,fx,k,ik,R₀,row₀,card₀,min₀⟩ := old
    obtain_dep ⟨R,xR,row⟩ := rows x xq sx
    obtain ⟨card,minR⟩ := same x R (sub x xq) sx xR i k r R₀ hi fx ik row₀ card₀ min₀
    exact ⟨i,hi,fx,k,ik,R,row,card,minR⟩
  exact ⟨Q,budgetTree_same_rank Z tree sub qt sq (fun _ h => h)
    (fun x hx => (tree.2.2.1 x (sub x hx)).2) rank,sub,rows⟩

#print axioms native_prune_rows
#print axioms native_prune_rows_same
end Formalizations.MeetingMADNegativeInner


