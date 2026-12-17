import InternalTukey
import DenseSpectrum

/-! Minimization and comparison of definable internal relational systems. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)



namespace InternalRelation
variable {S T : InternalRelation M} {I : kpair_convention_l.Interpretation M} {a b : M.Domain}

theoremₛ below_iff : S.Below I a ↔ ¬ S.Upper I a := by
  constructor
  · rintro low ⟨A,size,sub,hit⟩
    obtain_dep ⟨x,hx,no⟩ := low A size sub
    obtain_dep ⟨y,hy,ok⟩ := hit x hx
    exact no y hy ok
  intro no A size sub
  apply Classical.byContradiction
  intro none
  apply no
  refine ⟨A,size,sub,fun x hx => ?_⟩
  exact Classical.byContradiction fun miss => none ⟨x,hx,fun y hy ok => miss ⟨y,hy,ok⟩⟩

theoremₛ minimum_iff : S.Minimum I a ↔ LeastSize I a S.Covers := by
  constructor
  · rintro ⟨card,up,low⟩
    exact ⟨card,up,fun i lt A size h => below_iff.mp (low i lt) ⟨A,size,h⟩⟩
  rintro ⟨card,up,low⟩
  refine ⟨card,up,fun i lt => below_iff.mpr ?_⟩
  rintro ⟨A,size,h⟩
  exact low i lt A size h

theoremₛ exists_minimum {n} (φ : UnarySchema n) (ρ : Env M n)
    (read : ∀ α, φ.denote ρ α ↔ S.Upper pairs α) (ord : M.IsOrdinal a) (up : S.Upper pairs a) :
    ∃ b, S.Minimum pairs b := by
  obtain_dep ⟨b,h⟩ := Characteristics.least_size Z (W := S.Covers) φ ρ read ord up
  exact ⟨b,minimum_iff.mpr h⟩

theoremₛ Minimum.le (h : S.Minimum pairs a) (ord : M.IsOrdinal b) (up : S.Upper pairs b) :
    a = b ∨ M.mem a b := by
  rcases KP.ordinal_trichotomy_l kp h.1.1 ord with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  exact (below_iff.mp (h.2.2 b gt) up).elim

theoremₛ Minimum.ge (h : S.Minimum pairs a) (ord : M.IsOrdinal b)
    (low : ∀ i, M.mem i b → S.Below pairs i) : b = a ∨ M.mem b a := by
  rcases KP.ordinal_trichotomy_l kp ord h.1.1 with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  exact (below_iff.mp (low a gt) h.2.1).elim

theoremₛ Minimum.unique (h : S.Minimum pairs a) (k : S.Minimum pairs b) : a = b := by
  rcases h.le Z k.1.1 k.2.1 with eq | lt
  · exact eq
  exact (below_iff.mp (k.2.2 a lt) h.2.1).elim

theoremₛ Reduces.le (f : S.Reduces T pairs) (h : S.Minimum pairs a) (k : T.Minimum pairs b) :
    a = b ∨ M.mem a b :=
  h.le Z k.1.1 (f.upper Z k.1.1 k.2.1)

end InternalRelation

end InfinitaryCombinatorics.CountableSupport
