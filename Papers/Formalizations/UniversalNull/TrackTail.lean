import Formalizations.UniversalNull.TrackBox
import Formalizations.UniversalNull.HalfTransport

/-! A bijection of bit addresses transports both initial segments and
cofinite agreement. Uniformity over the tracks is proved internally. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)

section
variable (M : Structure.{u})
set_predicate AddressAt_d / addressAt_m (i k J E w) bound in M :=
  ⟪∃ c ∈ E, bit_sat_l(J,c,i,w,k)⟫
set_predicate OnTrack_d / onTrack_m (w P J c U h x y) in M :=
  ⟪x ∈ P ∧ y ∈ P ∧ ∃ u ∈ U, ∃ v, entry_sat_l(u,v,h) ∧
    tape_sat_l(w,J,c,w,u,x) ∧ tape_sat_l(w,J,c,w,v,y)⟫
set_predicate TrackLimit_d / trackLimit_m (m c n h U J P w) bound in M :=
  ⟪∀ x y a b, OnTrack_d(w,P,J,c,U,h,x,a) → OnTrack_d(w,P,J,c,U,h,y,b) →
    tailEq_sat_l(n,x,y) → tailEq_sat_l(m,a,b)⟫
end

include Z hw index

theoremₛ unpack_bound (hn : M.mem n w) :
    ∃ m, M.mem m w ∧ ∀ k, M.mem k n → ∀ c i, Bit_d M J c i w k → M.mem i m := by
  let ρ := (((Definable.nilEnv w).push w).push E).push J
  let φ : BinarySchema 3 := {code := closedₛ[addressAt_m_freeClosed] addressAt_m}
  have read k i : φ.denote ρ k i ↔ AddressAt_d M i k J E w :=
    readₛ addressAt_sat_l M Z.1 ((ρ.push k).push i)
  have f : fin n := ⟨n,hn,CantorMass.refl Z n⟩
  obtain_dep ⟨m,hm,all⟩ := finite_threshold Z hw f φ ρ (by
    intro k hk
    obtain_dep ⟨c,hc,i,hi,bit⟩ := index.2.2.2 k ((hw.isOrdinal kp).transitive n hn k hk)
    exact ⟨i,hi,(read k i).mpr ⟨c,hc,bit⟩⟩)
  refine ⟨m,hm,?_⟩
  intro k hk c i bit
  obtain_dep ⟨j,_,jm,h⟩ := all k hk
  obtain_dep ⟨d,_,b⟩ := (read k j).mp h
  exact (index.2.2.1 d j c i k b bit).2 ▸ jm

include py

omit Z hw in
theoremₛ read_tail (bound : ∀ k, M.mem k n → ∀ c i, Bit_d M J c i w k → M.mem i m)
    (hc : M.mem c E) (hx : M.mem x P) (hy : M.mem y P)
    (tx : Tape_d M w J c w u x) (ty : Tape_d M w J c w v y)
    (eq : TailEq_d M n u v) : TailEq_d M m x y := by
  intro i out
  by_cases hi : M.mem i w
  · obtain_dep ⟨k,_,bit⟩ := index.1 c hc i hi
    exact (tx i hi k bit).symm.trans
      ((eq k (fun h => out (bound k h c i bit))).trans (ty i hi k bit))
  exact iff_of_false (fun h => hi ((py x).mp hx i h)) (fun h => hi ((py y).mp hy i h))

include fe in
theoremₛ tail_by_track (fh : fn h P P)
    (each : ∀ c, M.mem c E → ∀ n, M.mem n w → ∃ m, M.mem m w ∧ TrackLimit_d M m c n h U J P w) :
    TailMap_d M w U h := by
  intro d hd
  obtain_dep ⟨n,hn,bound⟩ := unpack_bound Z hw index hd
  let ρ := ((((((Definable.nilEnv w).push w).push P).push J).push U).push h).push n
  let φ : BinarySchema 6 := {code := closedₛ[trackLimit_m_freeClosed] trackLimit_m}
  have read c m : φ.denote ρ c m ↔ TrackLimit_d M m c n h U J P w :=
    readₛ trackLimit_sat_l M Z.1 ((ρ.push c).push m)
  obtain_dep ⟨m,hm,all⟩ := finite_threshold Z hw fe φ ρ (by
    intro c hc
    obtain_dep ⟨r,hr,lim⟩ := each c hc n hn
    exact ⟨r,hr,(read c r).mpr lim⟩)
  obtain_dep ⟨l,hl,up⟩ := tracks_bound Z hw fe index hm
  refine ⟨l,hl,?_⟩
  intro x hx y hy eq u v xu yv k out
  by_cases hk : M.mem k w
  · obtain_dep ⟨c,hc,i,hi,bit⟩ := index.2.2.2 k hk
    obtain_dep ⟨r,_,rm,lim⟩ := all c hc
    obtain_dep ⟨x',hx',tx⟩ := read_track Z py index c x
    obtain_dep ⟨y',hy',ty⟩ := read_track Z py index c y
    obtain_dep ⟨u',hu',tu⟩ := read_track Z py index c u
    obtain_dep ⟨v',hv',tv⟩ := read_track Z py index c v
    have e := (read c r).mp lim x' y' u' v' ⟨hx',hu',x,hx,u,xu,tx,tu⟩
      ⟨hy',hv',y,hy,v,yv,ty,tv⟩ (read_tail py index bound hc hx' hy' tx ty eq)
    have ir : ¬ M.mem i r := fun h =>
      out (up c hc i (((hw.isOrdinal kp).mem hm).transitive r rm i h) k bit)
    exact (tu i hi k bit).trans ((e i ir).trans (tv i hi k bit).symm)
  exact iff_of_false (fun e => hk ((py u).mp (fh.output_mem_of_pairMember xu) k e))
    (fun e => hk ((py v).mp (fh.output_mem_of_pairMember yv) k e))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
