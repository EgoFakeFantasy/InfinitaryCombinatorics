import InfinitaryCombinatorics.InnerModel.Guessing.Closure
import InfinitaryCombinatorics.InnerModel.Lists.SupportClub

/-! # Every finite-support layer has a club of regular cuts

The bound concerns values below the cut, even for a graph whose
whole range or domain is much larger. All shifts act in the same
layer. No external standardness of the finite supports is used.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable (E : Extensional M) in
set_predicate RegularCut / regularCut_m (Y β) in M using E :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(β) ∧
    ∀ a ∈ β, ∀ q ∈ Y,
      (∀ x y z, rd_entry0_sat_l(x,y,q) → rd_entry0_sat_l(x,z,q) → y = z) →
      ∃ i ∈ β, ∀ x ∈ a, ∀ y ∈ β, rd_entry0_sat_l(x,y,q) → y ∈ i⟫

variable {w μ Y H S β q a i l f g x y : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable (s : Fs_layer_d k w μ Y H S)
  (sh : Ot_shift_d I μ i l f) (fg : Rd_entry_d f g H)
include s sh fg

private theoremₛ fixed_value (xx : Rd_entry_d x x g) (qq : Rd_entry_d q q g)
    (ym : M.mem y μ) (xy : Rd_entry_d x y q)
    (uniq : ∀ z, Rd_entry_d x z q → y = z) : Rd_entry_d y y g := by
  have yy := s.trans μ s.index y ym
  obtain_dep ⟨z,_,yz⟩ := (s.action sh fg).map.2.1 y yy
  let ρ (b : M.Domain) : Env M 3 := ⟨Fin.cases x (Fin.cases b (fun _ => q)),fun _ => q⟩
  have read b : Formula.satisfies (ρ b) (rd_entry0_m (.bound 0) (.bound 1) (.bound 2)) ↔
      Rd_entry_d x b q := rd_entry0_sat_l Z.1 ..
  have xz := (read z).mp ((s.delta sh fg (rd_entry0_delta_l ..)
    (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) (ρ y) (ρ z)
    (Fin.cases xx (Fin.cases yz (fun _ => qq)))).mp ((read y).mpr xy))
  exact (uniq z xz).symm ▸ yz

private theoremₛ reflected_bound (yy : Rd_entry_d y y g)
    (il : Rd_entry_d i l g) (yl : M.mem y l) : M.mem y i := by
  let ρ (b : M.Domain) : Env M 3 := ⟨Fin.cases y (fun _ => b),fun _ => y⟩
  exact (s.delta sh fg (φ := .mem (.bound 0) (.bound 1)) (.mem ..)
    ⟨rfl,rfl⟩ (ρ i) (ρ l) (Fin.cases yy (fun _ => il))).mpr yl

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ regular_cuts (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) (s : Fs_layer_d k w μ Y H S) :
    ∃ D, Oc_club_d μ D ∧ ∀ β, M.mem β D → RegularCut (M := M) Y β := by
  obtain_dep ⟨E,ce,moves⟩ := s.seeds
  obtain_dep ⟨A,ca,low⟩ := support_club Z hw wm reg s
  obtain_dep ⟨B,cb,read⟩ := oc_inter_club_l I Z hw wm reg ce ca
  obtain_dep ⟨D,cd,acc⟩ := accumulation_club C hw wm reg cb
  obtain_dep ⟨L,cl,tail⟩ := oc_fixed_club_l C hw wm reg
  obtain_dep ⟨Γ,cg,both⟩ := oc_inter_club_l I Z hw wm reg cd cl
  refine ⟨Γ,cg,?_⟩
  intro β bg
  obtain ⟨bd,bl⟩ := (both β).mp bg
  have bm := cd.1.1 β bd
  have ab := acc β bd
  have ob := reg.isCardinal.1.mem bm
  have later {u v} (ub : M.mem u β) (vb : M.mem v β) :
      ∃ i, M.mem i β ∧ M.mem u i ∧ M.mem v i ∧ M.mem i B := by
    rcases ob.compare_eq_l Z.1 ub vb with eq | lt | gt
    · obtain_dep ⟨i,ib,ui,ic⟩ := ab.2 u ub
      exact ⟨i,ib,ui,eq ▸ ui,ic⟩
    · obtain_dep ⟨i,ib,vi,ic⟩ := ab.2 v vb
      exact ⟨i,ib,(ob.mem ib).transitive v vi u lt,vi,ic⟩
    · obtain_dep ⟨i,ib,ui,ic⟩ := ab.2 u ub
      exact ⟨i,ib,ui,(ob.mem ib).transitive u ui v gt,ic⟩
  refine ⟨ab.limit_l ob,?_⟩
  intro a ha q qy uniq
  obtain_dep ⟨t,tb,fix⟩ := fixed_before_limit Z hw s.toFs_system_d ob (tail β bl) qy ha
  obtain_dep ⟨i,ib,ti,ai,ic⟩ := later tb ha
  obtain ⟨ie,ia⟩ := (read i).mp ic
  refine ⟨i,ib,?_⟩
  intro x xa y yb xy
  obtain_dep ⟨l,lb,il,yl,lc⟩ := later ib yb
  obtain_dep ⟨f,g,sh,fg,_⟩ := s.toFs_system_d.move_l Z reg il (reg.isCardinal.1.transitive β bm l lb)
  have il' := moves sh fg ie ((read l).mp lc).1 (sh.move_l I)
  have xx := low i ia sh fg x ((ob.mem ib).transitive a ai x xa)
  have yy := fixed_value Z s sh fg xx (fix ti ib lb sh fg) (reg.isCardinal.1.transitive β bm y yb) xy
    (fun z xz => Z.1.eq_of_same_members y z (uniq x y z xy xz))
  exact reflected_bound Z s sh fg yy il' yl

end InfinitaryCombinatorics.DoddJensen.Guessing
