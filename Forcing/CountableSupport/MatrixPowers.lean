import ReflectRow
import MatrixExponent

/-! Exponentiation at a regular cardinal and at the successor of a closed cardinal. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
/-- Count functions into a regular uncountable cardinal by
their bounded ranges. The restrictions are sets in the model. -/
theoremₛ bound_by_range (hw : M.IsOmega w) (reg : M.IsRegularCardinal pairs γ)
    (inf : M.IsInfiniteCardinal pairs w γ) (lt : M.mem μ γ)
    (space : M.IsFunctionSpace pairs S μ γ)
    (small' : ∀ i, M.mem i γ → ∀ A, M.IsFunctionSpace pairs A μ i → card A γ) :
    card S γ := by
  have id' : card μ μ := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have refl : card γ γ := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have sub i (hi : M.mem i γ) (A) (h : M.IsFunctionSpace pairs A μ i) : M.MemberSubset A S := by
    intro f hf
    have fn := (h f).mp hf
    refine (space f).mpr ⟨fn.1,fn.2.1,?_⟩
    intro n hn
    obtain_dep ⟨m,hm,nm⟩ := fn.2.2 n hn
    exact ⟨m,reg.1.1.transitive i hi m hm,nm⟩
  obtainₛ Y,py := ⟪𝒫(S)⟫
  obtainₛ F,fn,law := ⟪i ∈ γ ↦ A ∈ Y | Formula.satisfies_isFunctionSpace_iff(A,μ,i)⟫ using pairs
  case total => exact fun _ _ => ZF.exists_functionSpace zf pairs μ _
  case unique => exact fun _ _ A B h k => Z.1.eq_of_same_members A B fun f => (h f).trans (k f).symm
  case bound => exact fun i A hi h => (py A).mpr (sub i hi A h)
  obtain_dep ⟨U,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  apply ZFC.infinite_union_l pairs Z hw inf (small_range Z reg.1.1 refl fn.1 fn.2.1 ran)
  · intro f
    constructor
    · intro hf
      have ff := (space f).mp hf
      obtain_dep ⟨R,range⟩ := ZF.exists_range_of_setFunction zf pairs ff.1 ff.2.1
      have into : M.MemberSubset R γ := fun y hy =>
        ((range y).mp hy).elim fun n h => ff.output_mem_of_pairMember h
      have size := small_range Z (reg.1.1.mem lt) id' ff.1 ff.2.1 range
      obtain_dep ⟨i,hi,cut'⟩ := regular_cut Z reg lt into size
      obtain_dep ⟨A,_,ia⟩ := fn.2.2 i hi
      refine ⟨A,(ran A).mpr ⟨i,ia⟩,(((law i A).mp ia).2 f).mpr ⟨ff.1,ff.2.1,?_⟩⟩
      intro n hn
      obtain_dep ⟨y,_,ny⟩ := ff.2.2 n hn
      exact ⟨y,cut' y ((range y).mpr ⟨n,ny⟩),ny⟩
    rintro ⟨A,ha,hf⟩
    obtain_dep ⟨i,ia⟩ := (ran A).mp ha
    exact (py A).mp (fn.output_mem_of_pairMember ia) f hf
  intro A ha
  obtain_dep ⟨i,ia⟩ := (ran A).mp ha
  obtain ⟨hi,h⟩ := (law i A).mp ia
  exact small' i hi A h

theoremₛ count_by_range (hw : M.IsOmega w) (reg : M.IsRegularCardinal pairs γ)
    (lt : M.mem w γ) (space : M.IsFunctionSpace pairs S w γ)
    (small' : ∀ i, M.mem i γ → ∀ A, M.IsFunctionSpace pairs A w i → card A γ) :
    M.IsCardinalOf pairs γ S := by
  have inf : M.IsInfiniteCardinal pairs w γ :=
    ⟨reg.1,ZF.exists_inclusionInjection zf pairs (reg.1.1.transitive.memberSubset lt)⟩
  exact ⟨reg.1,ZF.equinumerous_of_cardinalLessOrEqual zf pairs (base_le_sequences Z hw space)
    (bound_by_range Z hw reg inf lt space small')⟩

theoremₛ successor_power (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w k)
    (next : M.IsHartogsNumber pairs γ k) (sp : M.IsFunctionSpace pairs N w k)
    (bound : card N k) (space : M.IsFunctionSpace pairs S w γ) :
    M.IsCardinalOf pairs γ S := by
  have wk := (next.2 w (hw.isOrdinal kp)).mpr inf.2
  have kg := (next.2 k inf.1.1).mpr (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
  apply count_by_range Z hw (ZFC.hartogs_regular_l pairs Z hw inf next) wk space
  intro i hi A a
  obtain_dep ⟨j,hj⟩ := (next.2 i (next.1.mem hi)).mp hi
  obtainₛ id',bij := ⟪idₛ(w)⟫ using pairs
  obtain_dep ⟨f,hf⟩ := ZF.exists_functionSpaceTransportInjection zf pairs a sp bij hj
  obtain_dep ⟨l,hl⟩ := bound
  obtain_dep ⟨r,hr⟩ := ZF.exists_compositionInjection zf pairs hf hl
  obtain_dep ⟨t,ht⟩ := ZF.exists_inclusionInjection zf pairs (next.1.transitive.memberSubset kg)
  exact ZF.exists_compositionInjection zf pairs hr ht

end Matrix
end InfinitaryCombinatorics.CountableSupport
