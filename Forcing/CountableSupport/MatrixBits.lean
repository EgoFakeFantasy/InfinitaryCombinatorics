import RectangleCapture

/-! Encoding natural numbers by unary words in fresh rows of the upstream Cohen poset. -/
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
section
variable (M : Structure.{u})

set_predicate RowIndex_d / rowIndex_m (x n) in M :=
  ⟪∃ a b k, kpair_sat_l(x,a,b) ∧ kpair_sat_l(a,n,k)⟫

set_predicate DigitZero_d / digitZero_m (n o k v) in M :=
  ⟪∃ a, kpair_sat_l(a,n,k) ∧ kpair_sat_l(v,a,o)⟫

set_predicate BitAt_d / bitAt_m (p n k c) in M :=
  ⟪∃ a, kpair_sat_l(a,n,k) ∧ entry_sat_l(a,c,p)⟫

set_predicate Unary_d / unary_m (o l p n m) in M :=
  ⟪BitAt_d(p,n,m,l) ∧ ∀ k ∈ m, BitAt_d(p,n,k,o)⟫
end

/-- Find an unused row strictly above a prescribed digit, even
when the condition is only internally finite. -/
theoremₛ fresh_digit (hw : M.IsOmega w) (square : prod X w w)
    (hp : Fn_d pairs w X Y p) (hk : M.mem k w) :
    ∃ n, M.mem n w ∧ M.mem k n ∧
      ∀ a v, ent a v p → ∀ j, ¬KPair_d M a n j := by
  obtainₛ D,cut' := ⟪n ∈ w | ∃ x ∈ p, RowIndex_d(x,n)⟫
  let ρ := Definable.nilEnv w
  let φ : BinarySchema 0 := { code := closedₛ rowIndex_m (.bound 1) .newest }
  have rel x n : φ.denote ρ x n ↔ RowIndex_d M x n :=
    readₛ rowIndex_sat_l M Z.1 ((ρ.push x).push n) (.bound 1) .newest
  have small' : fin w D := by
    apply ZF.finite_defined_image_l pairs zf hw hp.2 φ ρ
    · intro x hx
      obtain_dep ⟨a,b,tag⟩ := hp.1.1.1 x hx
      obtain_dep ⟨n,_,j,_,key⟩ := (square a).mp (hp.1.2 a b ⟨x,tag,hx⟩).1
      exact ⟨n,(rel x n).mpr ⟨a,b,j,tag,key⟩⟩
    · intro x _ n m xn xm
      obtain_dep ⟨a,b,j,tag,key⟩ := (rel x n).mp xn
      obtain_dep ⟨a',b',j',tag',key'⟩ := (rel x m).mp xm
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact (kpair_injective_l M key key').1
    intro n
    refine (cut' n).trans ⟨fun ⟨_,x,hx,h⟩ => ⟨x,hx,(rel x n).mpr h⟩,?_⟩
    rintro ⟨x,hx,h⟩
    obtain_dep ⟨a,b,j,tag,key⟩ := (rel x n).mp h
    obtain_dep ⟨m,hm,d,_,key'⟩ := (square a).mp (hp.1.2 a b ⟨x,tag,hx⟩).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    exact ⟨hm,x,hx,(rel _ _).mp h⟩
  obtainₛ E,un := ⟪D ∪ {k}⟫
  obtain_dep ⟨n,hn,bound⟩ := ZF.finite_nat_bound_l pairs zf hw
    (ZF.finite_insert_l pairs zf hw small' un) (by
      intro a ha
      exact ((un a).mp ha).elim (fun h => ((cut' a).mp h).1) (fun e => e.symm ▸ hk))
  refine ⟨n,hn,bound k ((un k).mpr (.inr rfl)),?_⟩
  rintro a v ⟨x,tag,hx⟩ j key
  have nd := (cut' n).mpr ⟨hn,x,hx,a,v,j,tag,key⟩
  exact KP.mem_irrefl_d kp n (bound _ ((un n).mpr (.inl nd)))

/-- A finite graph of zeros in one row of Add(ω,ω). -/
theoremₛ zeros (hw : M.IsOmega w) (square : prod X w w)
    (ho : M.mem o Y) (hn : M.mem n w) (hm : M.mem m w) :
    ∃ q, Fn_d pairs w X Y q ∧
      ∀ a v, ent a v q ↔ v = o ∧ ∃ k, M.mem k m ∧ KPair_d M a n k := by
  obtainₛ q,law := ⟪k ∈ m ↦ v | DigitZero_d(n,o,k,v)⟫
  case total =>
    intro k _
    obtain_dep ⟨a,tag⟩ := pairs.total n k
    obtain_dep ⟨v,key⟩ := pairs.total a o
    exact ⟨v,a,tag,key⟩
  case unique =>
    rintro k _ u v ⟨a,tag,au⟩ ⟨d,pair,dv⟩
    obtain rfl := kpair_unique_l M Z.1 tag pair
    exact kpair_unique_l M Z.1 au dv
  have edge a v : ent a v q ↔ v = o ∧ ∃ k, M.mem k m ∧ KPair_d M a n k := by
    constructor
    · rintro ⟨x,key,hx⟩
      obtain_dep ⟨k,hk,d,tag,dx⟩ := (law x).mp hx
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key dx
      exact ⟨rfl,k,hk,tag⟩
    rintro ⟨rfl,k,hk,tag⟩
    obtain_dep ⟨x,key⟩ := pairs.total a v
    exact ⟨x,key,(law _).mpr ⟨k,hk,a,tag,key⟩⟩
  refine ⟨q,⟨⟨⟨?_,fun a x y ax ay => ((edge a x).mp ax).1.trans ((edge a y).mp ay).1.symm⟩,
    ?_⟩,?_⟩,edge⟩
  · intro x hx
    obtain_dep ⟨_,_,a,_,key⟩ := (law x).mp hx
    exact ⟨_,_,key⟩
  · intro a v av
    obtain_dep ⟨eq,k,hk,key⟩ := (edge a v).mp av
    exact ⟨(square a).mpr ⟨n,hn,k,hw.transitive kp m hm k hk,key⟩,eq.symm ▸ ho⟩
  let ρ := ((Definable.nilEnv w).push n).push o
  let φ : BinarySchema 2 := {
    code := closedₛ digitZero_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel k v : φ.denote ρ k v ↔ DigitZero_d M n o k v :=
    readₛ digitZero_sat_l M Z.1 ((ρ.push k).push v)
      (.bound 3) (.bound 2) (.bound 1) .newest
  apply ZF.finite_defined_image_l pairs zf hw
    (X := m) ⟨m,hm,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩ φ ρ
  · intro k _
    obtain_dep ⟨a,tag⟩ := pairs.total n k
    obtain_dep ⟨v,key⟩ := pairs.total a o
    exact ⟨v,(rel k v).mpr ⟨a,tag,key⟩⟩
  · intro k _ u v hu hv
    obtain_dep ⟨a,tag,au⟩ := (rel _ _).mp hu
    obtain_dep ⟨d,pair,dv⟩ := (rel _ _).mp hv
    obtain rfl := kpair_unique_l M Z.1 tag pair
    exact kpair_unique_l M Z.1 au dv
  intro v
  exact (law v).trans ⟨fun ⟨k,hk,h⟩ => ⟨k,hk,(rel _ _).mpr h⟩,
    fun ⟨k,hk,h⟩ => ⟨k,hk,(rel _ _).mp h⟩⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
