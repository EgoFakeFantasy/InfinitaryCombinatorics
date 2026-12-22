import Formalizations.UniversalNull.LaneWrite

/-! Bounds for the finitely many addresses needed to read an initial
segment of every active tape, without any ordering assumption on the grid. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}


open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
variable {a' b' x' y' i' j' u' v' : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (prod : M.IsCartesianProduct pairs X w P)
    (hN : M.mem N w) (pieces : Pieces_d pairs w P X N f)
variable (grid : Bits_d M w C J o e)
variable (fin : Finite_d pairs w C)

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Operates_d / operates_m (w P C J o e N f h) in M using K₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,P,P) ∧
    ∀ u v, entry_sat_l(u,v,h) → shift_sat_l(w,P,C,J,o,e,N,f,u,v)⟫

include hw py prod hN pieces grid in
theoremₛ operation : ∃ h, Operates_d pairs w P C J o e N f h := by
  obtainₛ h,fn,read := ⟪u ∈ P ↦ v ∈ P | v ∈ P ∧ shift_sat_l(w,P,C,J,o,e,N,f,u,v)⟫ using pairs
  case total => exact fun u _ => shift_total Z hw py prod hN pieces grid u
  case unique => exact fun _ _ _ _ p q => shift_unique Z hw py hN pieces grid p.1 q.1 p.2 q.2
  exact ⟨h,fn,fun _ _ p => ((read _ _).mp p).2.2⟩

include hw py hN pieces grid in
theoremₛ write_shift (op : Operates_d pairs w P C J o e N f h) (hu : M.mem u P) (hv : M.mem v P)
    (s : Shift_d pairs w P C J o e N f u v) : ent u v h := by
  obtain_dep ⟨v',hv',uv'⟩ := op.1.2.2 u hu
  exact (shift_unique Z hw py hN pieces grid hv' hv (op.2 u v' uv') s) ▸ uv'

include hw grid fin in
theoremₛ address_bound (hn : M.mem n w) :
    ∃ l, M.mem l w ∧ ∀ c, M.mem c C → ∀ i, M.mem i n → ∀ u,
      Bit_d M J c i o u ∨ Bit_d M J c i e u → M.mem u l := by
  obtain_dep ⟨k,hk,key⟩ := bit_bound Z hw fin grid hn o grid.1
  obtain_dep ⟨p,hp,data⟩ := bit_bound Z hw fin grid hn e grid.2.1
  obtain_dep ⟨l,hl,kl,pl⟩ := join_nat Z hw hk hp
  exact ⟨l,hl,fun c hc i hi u h => h.elim (fun b => kl u (key c hc i hi u b))
    (fun b => pl u (data c hc i hi u b))⟩

include Z hw grid in
theoremₛ read_prefix (hn : M.mem n w)
    (bound : ∀ c, M.mem c C → ∀ i, M.mem i n → ∀ k,
      Bit_d M J c i o k ∨ Bit_d M J c i e k → M.mem k l)
    (hc : M.mem c C) (ta : Tapes_d M w P J o e c u a x)
    (tb : Tapes_d M w P J o e c v b y) (eq : CantorMass.Agree_d M l u v) :
    CantorMass.Agree_d M n a b ∧ CantorMass.Agree_d M n x y := by
  have nw := (hw.isOrdinal kp).transitive.memberSubset hn
  constructor
  · intro i hi
    have iw := nw i hi
    obtain_dep ⟨k,_,bit⟩ := grid.2.2.2.1 c hc i iw o grid.1
    exact (ta.2.2.1 i iw k bit).symm.trans
      ((eq k (bound c hc i hi k (.inl bit))).trans (tb.2.2.1 i iw k bit))
  intro i hi
  have iw := nw i hi
  obtain_dep ⟨k,_,bit⟩ := grid.2.2.2.1 c hc i iw e grid.2.1
  exact (ta.2.2.2 i iw k bit).symm.trans
    ((eq k (bound c hc i hi k (.inr bit))).trans (tb.2.2.2 i iw k bit))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
