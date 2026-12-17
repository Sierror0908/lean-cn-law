## Highway works, vehicle restrictions and authority

[Highway Law](https://jtj.wuhan.gov.cn/bsfw/yjscjzt/djys/zcjj/202508/t20250819_2635037.shtml) · cn_05_026 · 2017-11-05 · [Highway Safety Protection Regulation](https://xxgk.mot.gov.cn/jigou/fgs/202006/t20200623_3307992.html) · 2011-07-01

`CnLaw.Semantics.Economic.HighwayProtection.Permits` · `CnLaw.Semantics.HighwayProtection`

| Article | Facts and limits | Proofs |
| --- | --- | --- |
| 44.2 | For construction requiring occupation, excavation or realignment, the project owner needs prior transport consent and, if traffic safety is affected, police consent too. Excavation for other construction also counts. Outside that role the check is undetermined. | `excavation_consent`, `wrong_builder` |
| 45 | Crossings for bridges, aqueducts or utility installations and installations on highway land require prior transport consent. If traffic safety is affected, both consents and technical compliance are necessary. | `facilities_safety` |
| 47.1 | Use 200 m around large and medium highway bridges and crossings, 100 m outside tunnel portals. Regulation Art. 17(1)(1) measures 100 m for national, provincial and county roads and 50 m for township roads from the outer edge of highway land for covered activities. In centimetres, within includes equality. Another 1 cm falls outside that branch. Missing distances remain unknown. | `distance_inside`, `distance_bounds`, `unknown_distance` |
| 47.1 | Blasting is prohibited in any covered zone. Sand excavation, quarrying, earth removal and dumping are listed too. Other activities require a safety threat. Determine the area above tunnels separately. | `blasting_zone` |
| 47.2 | For flood-control dams in a shared zone, prior provincial transport approval jointly with the basin authority alone and effective safeguards meet the regulatory combination in Art. 17(2) but lack the statutory water department. Both checks fail for emergency river widening without protection. | `joint_approval`, `no_protection` |
| 48.1–2 | Check iron-wheeled vehicles, tracked vehicles and other potentially damaging machinery separately from exceptions. Farm machinery needs local field work and a short trip. Military vehicles need a mission requiring travel. Both still require safeguards. Unknown precautions leave breach unresolved. | `vehicle_grounds`, `precautions_remain` |
| 50.1 | Subtract each applicable limit for the same facility in grams or millimetres. A difference of 0 is within limits, positive 1 exceeds them. Necessary travel over the load limit on a road or bridge requires county-level or higher local transport approval and effective safeguards as prescribed. | `strict_excess`, `unknown_limit`, `load_trigger`, `approval_alone` |
| 50.1 | Height, width or length alone triggers the general prohibition but not the load clause. For necessary indivisible transport, Regulation Art. 35 requires application for roads, bridges and tunnels, omitting vehicle ferries. Indivisible oversized cargo also calls for designated time, route, speed and conspicuous marking. | `dimensions_only`, `travel_conditions` |
| 56.1 | In a designated zone the building and above-ground structure ban excepts highway protection or maintenance. Maintenance does not waive prior approval for buried cables. Unknown approval leaves noncompliance unresolved. | `construction_ban`, `maintenance_cable` |
| 57 | The highway agency needs the decision under Art. 8(4) for the transport authority’s highway duties in this chapter. Art. 47(2) stays excluded even with a decision. | `reserved_power` |

The cited law paragraphs match the Wuhan transport authority text and the fixed mirror. Unknown or conflicting evidence is recorded as undetermined for the affected fact. Each result concerns one condition. Compensation, restoration, assistance costs, boundary markers and penalties are outside scope.

**Questions for legal review.** Check the basin authority’s competence and whether its participation satisfies the statutory requirement in the particular basin. The model compares named participants only. It does not treat emergency works as a blanket exemption. Regulation Arts. 17 and 20 distinguish general zones from river sand rules. Arts. 11 and 13 concern construction control zones, whose actual boundaries require evidence.

Regulation Arts. 27–28 address construction applications and police traffic consent. Arts. 33 and 35–38 and the [oversize transport rules](https://xxgk.mot.gov.cn/2020/gz/202112/t20211221_3632243.html) (2021 revision, Arts. 6 and 8) provide a permit procedure even for qualifying dimensional excess. Review how this relates to Art. 50. Application does not establish approval or lawful travel. These differences do not establish a legislative defect.
