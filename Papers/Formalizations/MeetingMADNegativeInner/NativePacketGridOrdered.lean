import Formalizations.MeetingMADNegativeInner.NativePacketGrid
import Formalizations.MeetingMADNegativeInner.FiniteIncreasingEnumeration

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PacketOrderedEnumeration_d / packetOrderedEnumeration_m (K g n h) in M using I :=
  ⟪∃ k Q, entry_sat_l(n,k,K) ∧ entry_sat_l(n,Q,g) ∧
    Formula.satisfies_isBijectionFromTo_iff(h,k,Q) ∧
    ∀ i j x y, i ∈ j → entry_sat_l(i,x,h) → entry_sat_l(j,y,h) → x ∈ y⟫

variable {w K D W g : M.Domain}

/-- The actual row bijections are selected inside the model. Their
graphs are bounded by the one power set of ω×ω, so replacement
does not presume any externally chosen family. -/
theoremₛ packet_ordered_row_enumerations (hw : M.IsOmega w)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (fn : M.IsSetFunctionFromTo pairs g w D)
    (law : PacketArity_d pairs w K g) :
    ∃ P E, M.IsSetFunctionFromTo pairs E w P ∧
      ∀ n k Q h, Entry_d M n k K → Entry_d M n Q g → Entry_d M n h E →
        M.IsSetBijectionFromTo pairs h k Q ∧
        ∀ i j x y, M.mem i j → Entry_d M i x h → Entry_d M j y h → M.mem x y := by
  obtain_dep ⟨V,prod⟩ := ZF.exists_cartesianProduct zf pairs w w
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf V
  let ρ := (((Definable.nilEnv K).push K).push g)
  let φ : BinarySchema 2 := { code := closedₛ packetOrderedEnumeration_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read n h : φ.denote ρ n h ↔ PacketOrderedEnumeration_d pairs K g n h :=
    readₛ packetOrderedEnumeration_sat_l pairs Z.1 ((ρ.push n).push h)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨E,fe,choice⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := P) (by
    intro n hn
    obtain_dep ⟨Q,hQ,nQ⟩ := fn.2.2 n hn
    obtain_dep ⟨sub,k,nk,size⟩ := law n Q nQ
    have hk := arity.output_mem_of_pairMember nk
    obtain_dep ⟨h,bj,inc⟩ := finite_subset_increasing_bijection Z hw hk sub size
    have hsub : M.MemberSubset h V := by
      intro p hp
      obtain_dep ⟨a,x,pair⟩ := bj.1.1.1.1 p hp
      have ax : Entry_d M a x h := ⟨p,pair,hp⟩
      have aw := (hw.isOrdinal kp).transitive k hk a (bj.1.1.input_mem_of_pairMember ax)
      have xw := sub x (bj.1.1.output_mem_of_pairMember ax)
      exact (prod p).mpr ⟨a,aw,x,xw,pair⟩
    exact ⟨h,(pow h).mpr hsub,(read n h).mpr ⟨k,Q,nk,nQ,bj,inc⟩⟩)
  refine ⟨P,E,fe,?_⟩
  intro n k Q h nk nQ nh
  obtain_dep ⟨k',Q',nk',nQ',bj,inc⟩ := (read n h).mp (choice n h nh)
  have ek := arity.1.2 n k k' nk nk'
  have eQ := fn.1.2 n Q Q' nQ nQ'
  exact ek.symm ▸ eQ.symm ▸ ⟨bj,inc⟩

/-- Map the literal finite grid onto the generic packet rows, with
an actual internally chosen bijection on EACH row. The grid carrier
and every map graph are model objects. -/
theoremₛ packet_grid_map_ordered (hw : M.IsOmega w)
    (arity : M.IsSetFunctionFromTo pairs K w w)
    (fn : M.IsSetFunctionFromTo pairs g w D)
    (law : PacketArity_d pairs w K g)
    (grid : ∀ p, M.mem p W ↔ ∃ n, M.mem n w ∧ ∃ k a,
      Entry_d M n k K ∧ M.mem a k ∧ KPair_d M p n a) :
    ∃ F, M.IsSetFunctionFromTo pairs F W w ∧
      ∀ n k Q, Entry_d M n k K → Entry_d M n Q g →
        ∃ h, M.IsSetBijectionFromTo pairs h k Q ∧
          (∀ i j x y, M.mem i j → Entry_d M i x h → Entry_d M j y h → M.mem x y) ∧
          ∀ a x p, KPair_d M p n a →
            (Entry_d M a x h ↔ Entry_d M p x F) := by
  obtain_dep ⟨P,E,fe,each⟩ := packet_ordered_row_enumerations Z hw arity fn law
  let ρ := (Definable.nilEnv E).push E
  let φ : BinarySchema 1 := { code := closedₛ packetGridValue_m (.bound 2) (.bound 1) .newest }
  have read p x : φ.denote ρ p x ↔ PacketGridValue_d M E p x :=
    readₛ packetGridValue_sat_l M Z.1 ((ρ.push p).push x) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,ff,choice⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := W) (Y := w) (by
    intro p hp
    obtain_dep ⟨n,hn,k,a,nk,ha,pair⟩ := (grid p).mp hp
    obtain_dep ⟨Q,hQ,nQ⟩ := fn.2.2 n hn
    obtain_dep ⟨h,hh,nh⟩ := fe.2.2 n hn
    have bh := (each n k Q h nk nQ nh).1
    obtain_dep ⟨x,hx,ax⟩ := bh.1.1.2.2 a ha
    exact ⟨x,(law n Q nQ).1 x hx,(read p x).mpr ⟨n,a,h,pair,nh,ax⟩⟩)
  refine ⟨F,ff,?_⟩
  intro n k Q nk nQ
  have hn := arity.input_mem_of_pairMember nk
  obtain_dep ⟨h,hh,nh⟩ := fe.2.2 n hn
  obtain ⟨bj,inc⟩ := each n k Q h nk nQ nh
  refine ⟨h,bj,inc,?_⟩
  intro a x p pair
  constructor
  · intro ax
    have ha := bj.1.1.input_mem_of_pairMember ax
    have hp := (grid p).mpr ⟨n,hn,k,a,nk,ha,pair⟩
    obtain_dep ⟨y,hy,py⟩ := ff.2.2 p hp
    obtain_dep ⟨n',a',h',pa',nh',ay⟩ := (read p y).mp (choice p y py)
    obtain ⟨en,ea⟩ := kpair_injective_l M pa' pair
    subst n'
    subst a'
    have eh := fe.1.2 n h' h nh' nh
    subst h'
    have ex := bj.1.1.1.2 a y x ay ax
    exact ex ▸ py
  · intro px
    obtain_dep ⟨n',a',h',pa',nh',ax⟩ := (read p x).mp (choice p x px)
    obtain ⟨en,ea⟩ := kpair_injective_l M pa' pair
    subst n'
    subst a'
    have eh := fe.1.2 n h' h nh' nh
    exact eh ▸ ax

end Formalizations.MeetingMADNegativeInner