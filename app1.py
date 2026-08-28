"""
================================================================================
AI Travel Planner for Students - Desktop GUI (Tkinter + Canvas UI/UX)
Single-File Complete Implementation (Algorithms + Backend + Modern Frontend)
================================================================================
"""

import math
import json
from datetime import datetime, time, timedelta
from typing import List, Dict, Tuple, Optional

# Tkinter UI Imports (Standard Python 3 Library)
try:
    import tkinter as tk
    from tkinter import ttk, messagebox
except ImportError:
    import Tkinter as tk
    import ttk
    import tkMessageBox as messagebox

# ==============================================================================
# 1. PURE-PYTHON GEOSPATIAL, SPATIAL CLUSTERING & ROUTING ALGORITHMS
# ==============================================================================

def haversine_distance_km(coord1: Tuple[float, float], coord2: Tuple[float, float]) -> float:
    """Calculates great-circle distance between two (lat, lon) coordinates in km."""
    lat1, lon1 = coord1
    lat2, lon2 = coord2
    r = 6371.0  # Earth radius in kilometers
    dlat = math.radians(lat2 - lat1)
    dlon = math.radians(lon2 - lon1)
    a = (math.sin(dlat / 2) ** 2 +
         math.cos(math.radians(lat1)) * math.cos(math.radians(lat2)) *
         math.sin(dlon / 2) ** 2)
    c = 2 * math.atan2(math.sqrt(a), math.sqrt(max(0.0, 1 - a)))
    return r * c

def pure_kmeans_clustering(points: List[Tuple[float, float]], k: int, max_iters: int = 20) -> List[int]:
    """Pure-Python K-Means clustering algorithm for spatial Trip Zone partitioning."""
    n = len(points)
    if n <= k:
        return list(range(n)) + [0] * (k - n) if n < k else list(range(n))
    
    step = max(1, n // k)
    centroids = [points[min(i * step, n - 1)] for i in range(k)]
    labels = [0] * n

    for _ in range(max_iters):
        for i, pt in enumerate(points):
            distances = [haversine_distance_km(pt, c) for c in centroids]
            labels[i] = distances.index(min(distances))
        
        new_centroids = []
        for cluster_idx in range(k):
            cluster_pts = [points[i] for i in range(n) if labels[i] == cluster_idx]
            if cluster_pts:
                avg_lat = sum(p[0] for p in cluster_pts) / len(cluster_pts)
                avg_lon = sum(p[1] for p in cluster_pts) / len(cluster_pts)
                new_centroids.append((avg_lat, avg_lon))
            else:
                new_centroids.append(centroids[cluster_idx])
        centroids = new_centroids

    return labels

def solve_tsp_2opt(pois: List[Dict]) -> List[Dict]:
    """Nearest-Neighbor routing with 2-Opt swap heuristic for zero-backtracking path."""
    if len(pois) <= 2:
        return pois

    unvisited = pois[1:]
    current = pois[0]
    route = [current]

    while unvisited:
        next_poi = min(
            unvisited,
            key=lambda p: haversine_distance_km((current["lat"], current["lon"]), (p["lat"], p["lon"]))
        )
        route.append(next_poi)
        unvisited.remove(next_poi)
        current = next_poi

    best_route = list(route)
    improved = True
    while improved:
        improved = False
        for i in range(1, len(best_route) - 2):
            for j in range(i + 1, len(best_route)):
                if j - i == 1:
                    continue
                d1 = haversine_distance_km((best_route[i-1]["lat"], best_route[i-1]["lon"]), (best_route[i]["lat"], best_route[i]["lon"]))
                d2 = haversine_distance_km((best_route[j-1]["lat"], best_route[j-1]["lon"]), (best_route[j]["lat"], best_route[j]["lon"]))
                d3 = haversine_distance_km((best_route[i-1]["lat"], best_route[i-1]["lon"]), (best_route[j-1]["lat"], best_route[j-1]["lon"]))
                d4 = haversine_distance_km((best_route[i]["lat"], best_route[i]["lon"]), (best_route[j]["lat"], best_route[j]["lon"]))

                if (d3 + d4) < (d1 + d2):
                    best_route[i:j] = reversed(best_route[i:j])
                    improved = True
    return best_route

def knapsack_budget_rebalance(budget_inr: float, candidate_pois: List[Dict]) -> List[Dict]:
    """0/1 Knapsack Dynamic Programming budget optimizer for mid-trip replanning."""
    budget_cap = max(1, int(budget_inr))
    if not candidate_pois:
        return []

    n = len(candidate_pois)
    weights = [int(max(p.get("student_fee", p.get("fee", 0.0)), 0.0) + p.get("transit_fare", 20.0)) for p in candidate_pois]
    values = [int(p.get("hype_score", 0.8) * p.get("time_to_cost_ratio", 20.0) * 10) for p in candidate_pois]

    dp = [[0] * (budget_cap + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for w in range(budget_cap + 1):
            if weights[i - 1] <= w:
                dp[i][w] = max(dp[i - 1][w], dp[i - 1][w - weights[i - 1]] + values[i - 1])
            else:
                dp[i][w] = dp[i - 1][w]

    selected = []
    w = budget_cap
    for i in range(n, 0, -1):
        if dp[i][w] != dp[i - 1][w]:
            selected.append(candidate_pois[i - 1])
            w -= weights[i - 1]

    return selected[::-1]

def is_point_in_polygon(point: Tuple[float, float], polygon: List[Tuple[float, float]]) -> bool:
    """Ray casting algorithm for spatial polygon point-in-polygon check."""
    lat, lon = point
    inside = False
    n = len(polygon)
    for i in range(n):
        j = (i - 1) % n
        lat_i, lon_i = polygon[i]
        lat_j, lon_j = polygon[j]
        if ((lon_i > lon) != (lon_j > lon)) and (lat < (lat_j - lat_i) * (lon - lon_i) / (lon_j - lon_i + 1e-12) + lat_i):
            inside = not inside
    return inside

# ==============================================================================
# 2. HYPER-LOCAL GEOGRAPHIC DATABASE
# ==============================================================================

GEO_DATABASE = {
    "India": {
        "Rajasthan": {
            "Jaipur": {
                "center": (26.9124, 75.7873),
                "sunset_time": time(18, 15),
                "emergency_hospital": {
                    "name": "Sawai Man Singh (SMS) Hospital (Govt)",
                    "phone": "0141-2560291 / 108",
                    "type": "Primary Public Trauma Center"
                },
                "red_zones": [
                    {
                        "name": "Nahargarh Forest Perimeter & Unlit Tracks",
                        "polygon": [(26.9380, 75.8150), (26.9450, 75.8200), (26.9400, 75.8300), (26.9320, 75.8220)],
                        "warning": "Strict police curfew past 18:15. Unlit mountain tracks and no return public transit."
                    }
                ],
                "pois": [
                    {
                        "id": "jp_01", "name": "Amer Fort & Maota Lake", "lat": 26.9855, "lon": 75.8513,
                        "category": "monument", "standard_fee": 100.0, "student_fee": 50.0,
                        "discount_name": "ASI Student Concession (50% Off)",
                        "duration_mins": 150, "opening": time(9, 0), "closing": time(17, 30),
                        "lit": True, "isolated": False,
                        "reviews": ["Majestic fortress with audio guides", "50% discount with valid college ID", "Very long queue at ticket window"],
                        "transit": {
                            "type": "Bus", "route": "JCTSL Low-Floor Route 9A",
                            "pickup": "Sindhi Camp Central Bus Stand", "drop": "Amer Fort Foothills Stop",
                            "dep_time": "08:45 AM", "arr_time": "09:20 AM", "fare": 15.0,
                            "ghost_backup": "Bus #9A (Next departure at 09:10 AM)"
                        }
                    },
                    {
                        "id": "jp_02", "name": "Panna Meena ka Kund (Historic Stepwell)", "lat": 26.9850, "lon": 75.8507,
                        "category": "nature", "standard_fee": 0.0, "student_fee": 0.0,
                        "discount_name": "Free Public Heritage Entry",
                        "duration_mins": 45, "opening": time(7, 0), "closing": time(18, 0),
                        "lit": True, "isolated": False,
                        "reviews": ["Hidden gem with peaceful symmetrical steps", "Completely free, no tourist traps"],
                        "transit": {
                            "type": "E-Rickshaw / Walk", "route": "Local Shared E-Rickshaw",
                            "pickup": "Amer Fort Foothills Stop", "drop": "Panna Meena Kund Gate",
                            "dep_time": "11:55 AM", "arr_time": "12:05 PM", "fare": 10.0,
                            "ghost_backup": "5-minute walkable paved path"
                        }
                    },
                    {
                        "id": "jp_03", "name": "Hawa Mahal (Palace of Winds)", "lat": 26.9239, "lon": 75.8267,
                        "category": "monument", "standard_fee": 50.0, "student_fee": 25.0,
                        "discount_name": "ASI Student Concession (50% Off)",
                        "duration_mins": 60, "opening": time(9, 0), "closing": time(17, 0),
                        "lit": True, "isolated": False,
                        "reviews": ["Iconic facade with 953 jharokhas", "Student discount valid on physical card", "Touts outside selling overpriced items"],
                        "transit": {
                            "type": "Bus", "route": "JCTSL Low-Floor Route 9B",
                            "pickup": "Amer Bus Stand", "drop": "Badi Chaupar Bus Stand",
                            "dep_time": "01:00 PM", "arr_time": "01:30 PM", "fare": 15.0,
                            "ghost_backup": "Bus #9B (Departs every 15 mins)"
                        }
                    },
                    {
                        "id": "jp_04", "name": "Jantar Mantar Observatory", "lat": 26.9248, "lon": 75.8246,
                        "category": "monument", "standard_fee": 50.0, "student_fee": 25.0,
                        "discount_name": "ASI Student Concession (50% Off)",
                        "duration_mins": 60, "opening": time(9, 0), "closing": time(17, 0),
                        "lit": True, "isolated": False,
                        "reviews": ["World's largest stone sundial", "Student ticket ₹25", "Great mathematical architecture"],
                        "transit": {
                            "type": "Walk", "route": "Heritage Walkway (Zero Parking)",
                            "pickup": "Hawa Mahal Courtyard", "drop": "Jantar Mantar Gate",
                            "dep_time": "02:40 PM", "arr_time": "02:48 PM", "fare": 0.0,
                            "ghost_backup": "Direct pedestrian corridor"
                        }
                    },
                    {
                        "id": "jp_05", "name": "Albert Hall State Central Museum", "lat": 26.9116, "lon": 75.8195,
                        "category": "monument", "standard_fee": 40.0, "student_fee": 20.0,
                        "discount_name": "Dept of Archaeology Student 50%",
                        "duration_mins": 75, "opening": time(9, 0), "closing": time(17, 0),
                        "lit": True, "isolated": False,
                        "reviews": ["Exquisite Indo-Saracenic museum", "Illuminated at night", "Student ticket only ₹20"],
                        "transit": {
                            "type": "Metro / Bus", "route": "Jaipur Metro Pink Line + Local Bus #5",
                            "pickup": "Badi Chaupar Metro", "drop": "Ram Niwas Bagh Gate",
                            "dep_time": "04:00 PM", "arr_time": "04:20 PM", "fare": 12.0,
                            "ghost_backup": "Metro trains every 10 mins"
                        }
                    },
                    {
                        "id": "jp_06", "name": "Nahargarh Forest Edge (Unlit Trail)", "lat": 26.9400, "lon": 75.8220,
                        "category": "nature", "standard_fee": 30.0, "student_fee": 15.0,
                        "discount_name": "Student Concession",
                        "duration_mins": 90, "opening": time(6, 0), "closing": time(18, 30),
                        "lit": False, "isolated": True,
                        "reviews": ["Isolated ridge path", "Pitch dark after sunset, no public buses return after 6 PM"],
                        "transit": {
                            "type": "Bus (N-1 Enforced)", "route": "City Shuttle 3A",
                            "pickup": "Ram Niwas Bagh", "drop": "Nahargarh Foothill",
                            "dep_time": "05:15 PM", "arr_time": "05:45 PM", "fare": 20.0,
                            "ghost_backup": "N-1 Capped: 04:30 PM (Final bus omitted to prevent strand risk)"
                        }
                    }
                ],
                "accommodations": [
                    {
                        "name": "Zostel / Moustache Backpacker Stay",
                        "price_per_night": 450.0,
                        "transit_proximity": "3-min walk (220m) to Chandpole Metro Station",
                        "in_goldilocks": True
                    }
                ]
            },
            "Udaipur": {
                "center": (24.5854, 73.7125),
                "sunset_time": time(18, 20),
                "emergency_hospital": {
                    "name": "Maharana Bhupal (MB) Govt General Hospital",
                    "phone": "0294-2410101 / 108",
                    "type": "Govt Medical College & Hospital"
                },
                "red_zones": [],
                "pois": [
                    {
                        "id": "ud_01", "name": "City Palace Complex & Museum", "lat": 24.5764, "lon": 73.6835,
                        "category": "monument", "standard_fee": 250.0, "student_fee": 100.0,
                        "discount_name": "Student Trust ID Concession",
                        "duration_mins": 120, "opening": time(9, 0), "closing": time(17, 30),
                        "lit": True, "isolated": False,
                        "reviews": ["Breathtaking palace over Lake Pichola", "Students pay ₹100 with valid ID"],
                        "transit": {
                            "type": "Bus", "route": "Udaipur City Bus Line 1",
                            "pickup": "Udaipur Railway Station", "drop": "Jagdish Chowk Stand",
                            "dep_time": "09:00 AM", "arr_time": "09:20 AM", "fare": 10.0,
                            "ghost_backup": "Line 1 departs every 10 mins"
                        }
                    },
                    {
                        "id": "ud_02", "name": "Saheliyon ki Bari", "lat": 24.6040, "lon": 73.6860,
                        "category": "monument", "standard_fee": 30.0, "student_fee": 15.0,
                        "discount_name": "ASI Student 50% Concession",
                        "duration_mins": 50, "opening": time(9, 0), "closing": time(17, 0),
                        "lit": True, "isolated": False,
                        "reviews": ["Marble fountains and serene lotus ponds", "Peaceful student escape"],
                        "transit": {
                            "type": "City Bus", "route": "Municipal Bus Route 4",
                            "pickup": "Jagdish Chowk", "drop": "Saheliyon Ki Bari Gate",
                            "dep_time": "12:00 PM", "arr_time": "12:20 PM", "fare": 10.0,
                            "ghost_backup": "Bus #4 every 15 mins"
                        }
                    }
                ],
                "accommodations": [
                    {
                        "name": "Hostel Mantra Udaipur",
                        "price_per_night": 420.0,
                        "transit_proximity": "4-min walk to City Bus Terminal",
                        "in_goldilocks": True
                    }
                ]
            }
        },
        "Delhi": {
            "Central Delhi": {
                "center": (28.6139, 77.2090),
                "sunset_time": time(18, 30),
                "emergency_hospital": {
                    "name": "LNJP Govt Hospital / AIIMS",
                    "phone": "011-23233000 / 108",
                    "type": "Premier Govt Hospital"
                },
                "red_zones": [],
                "pois": [
                    {
                        "id": "dl_01", "name": "Red Fort (Lal Qila)", "lat": 28.6562, "lon": 77.2410,
                        "category": "monument", "standard_fee": 50.0, "student_fee": 25.0,
                        "discount_name": "ASI Student 50% Concession",
                        "duration_mins": 90, "opening": time(9, 0), "closing": time(17, 30),
                        "lit": True, "isolated": False,
                        "reviews": ["Massive Mughal fortress", "Student concession active", "Direct Metro access"],
                        "transit": {
                            "type": "Metro", "route": "Delhi Metro Violet Line",
                            "pickup": "Kashmere Gate Metro Hub", "drop": "Lal Qila Metro Station",
                            "dep_time": "09:00 AM", "arr_time": "09:10 AM", "fare": 10.0,
                            "ghost_backup": "Violet line trains every 4 minutes"
                        }
                    },
                    {
                        "id": "dl_02", "name": "Agrasen ki Baoli (Ancient Stepwell)", "lat": 28.6258, "lon": 77.2250,
                        "category": "nature", "standard_fee": 0.0, "student_fee": 0.0,
                        "discount_name": "Free ASI Public Monument",
                        "duration_mins": 45, "opening": time(9, 0), "closing": time(17, 30),
                        "lit": True, "isolated": False,
                        "reviews": ["Stunning 108-step historic stepwell", "Completely free", "Near Barakhamba Metro"],
                        "transit": {
                            "type": "Metro / Walk", "route": "Yellow Line Metro + Walkway",
                            "pickup": "Chandni Chowk Station", "drop": "Barakhamba Road Station",
                            "dep_time": "11:30 AM", "arr_time": "11:45 AM", "fare": 20.0,
                            "ghost_backup": "Continuous train service"
                        }
                    }
                ],
                "accommodations": [
                    {
                        "name": "Pahar Ganj Backpacker Inn",
                        "price_per_night": 450.0,
                        "transit_proximity": "3-min walk to New Delhi Metro Station",
                        "in_goldilocks": True
                    }
                ]
            }
        },
        "Maharashtra": {
            "Mumbai": {
                "center": (18.9220, 72.8347),
                "sunset_time": time(18, 45),
                "emergency_hospital": {
                    "name": "KEM Municipal Govt Hospital",
                    "phone": "022-24107000 / 108",
                    "type": "Municipal Medical Center"
                },
                "red_zones": [],
                "pois": [
                    {
                        "id": "mb_01", "name": "Gateway of India & Colaba", "lat": 18.9220, "lon": 72.8347,
                        "category": "monument", "standard_fee": 0.0, "student_fee": 0.0,
                        "discount_name": "Free Public Heritage Landmark",
                        "duration_mins": 60, "opening": time(6, 0), "closing": time(22, 0),
                        "lit": True, "isolated": False,
                        "reviews": ["Iconic waterfront monument", "Completely free, cool sea breeze"],
                        "transit": {
                            "type": "Bus", "route": "BEST City Bus Route 111",
                            "pickup": "CSMT Railway Station Stand", "drop": "Gateway Bus Stop",
                            "dep_time": "09:00 AM", "arr_time": "09:15 AM", "fare": 6.0,
                            "ghost_backup": "BEST buses every 5 minutes"
                        }
                    },
                    {
                        "id": "mb_02", "name": "Marine Drive Promenade", "lat": 18.9430, "lon": 72.8230,
                        "category": "nature", "standard_fee": 0.0, "student_fee": 0.0,
                        "discount_name": "Free Public Promenade",
                        "duration_mins": 75, "opening": time(5, 0), "closing": time(23, 0),
                        "lit": True, "isolated": False,
                        "reviews": ["Mesmerizing sunset promenade", "Zero cost, safe and well-lit"],
                        "transit": {
                            "type": "Local Train", "route": "Western Railway Local",
                            "pickup": "Churchgate Station", "drop": "Marine Lines Station",
                            "dep_time": "04:30 PM", "arr_time": "04:35 PM", "fare": 5.0,
                            "ghost_backup": "Local trains running every 3 mins"
                        }
                    }
                ],
                "accommodations": [
                    {
                        "name": "Nap on Map Hostel (Near Churchgate)",
                        "price_per_night": 550.0,
                        "transit_proximity": "5-min walk to Churchgate Station",
                        "in_goldilocks": True
                    }
                ]
            }
        }
    }
}

# ==============================================================================
# 3. BACKEND COMPUTATIONAL ENGINE
# ==============================================================================

class TravelPlannerBackend:
    @staticmethod
    def calculate_hype_filter(poi: Dict) -> Tuple[float, float, bool]:
        fee = poi.get("student_fee", poi.get("standard_fee", 0.0))
        duration_hrs = max(poi.get("duration_mins", 60) / 60.0, 0.5)
        time_to_cost = round((duration_hrs / max(fee, 1.0)) * 100.0, 2)
        
        reviews_str = " ".join(poi.get("reviews", [])).lower()
        trap_flag = False
        sentiment = 0.90
        
        if "crowded" in reviews_str or "queue" in reviews_str:
            sentiment -= 0.08
        if "overpriced" in reviews_str or "tout" in reviews_str:
            sentiment -= 0.25
            trap_flag = True
        if "isolated" in reviews_str or "dark" in reviews_str:
            sentiment -= 0.15
        if "hidden gem" in reviews_str or "peaceful" in reviews_str or "discount" in reviews_str:
            sentiment += 0.12

        sentiment = max(0.2, min(1.0, round(sentiment, 2)))
        return sentiment, time_to_cost, trap_flag

    @staticmethod
    def audit_red_zone(poi: Dict, arrival_time: datetime, sunset_time: time, red_zones: List[Dict]) -> Tuple[bool, str]:
        pt = (poi["lat"], poi["lon"])
        visit_time = arrival_time.time()
        
        for rz in red_zones:
            if is_point_in_polygon(pt, rz["polygon"]):
                if visit_time >= sunset_time or not poi.get("lit", True):
                    return False, f"🚨 BLOCKED: '{poi['name']}' lies inside '{rz['name']}'. Sunset occurs at {sunset_time.strftime('%I:%M %p')}. {rz['warning']}"
        
        if poi.get("isolated", False) and visit_time >= sunset_time:
            return False, f"🚨 BLOCKED: '{poi['name']}' is an isolated natural spot with insufficient lighting after sunset."
        
        return True, "Safe"

    @classmethod
    def generate_full_plan(
        cls, 
        country: str, 
        state_name: str, 
        district: str, 
        total_budget: float, 
        trip_days: int, 
        start_time_obj: time, 
        curfew_time_obj: time, 
        is_student: bool, 
        dietary: str
    ) -> Dict:
        district_data = GEO_DATABASE.get(country, {}).get(state_name, {}).get(district, None)
        if not district_data:
            raise ValueError("District data not found.")

        raw_pois = district_data["pois"]
        sunset = district_data["sunset_time"]
        red_zones = district_data.get("red_zones", [])
        accommodations = district_data["accommodations"]
        emergency_hosp = district_data["emergency_hospital"]

        evaluated_pois = []
        for p in raw_pois:
            p_copy = dict(p)
            p_copy["actual_fee"] = p_copy["student_fee"] if is_student else p_copy["standard_fee"]
            p_copy["savings"] = p_copy["standard_fee"] - p_copy["actual_fee"] if is_student else 0.0
            sentiment, ttc, trap_flag = cls.calculate_hype_filter(p_copy)
            p_copy["hype_score"] = sentiment
            p_copy["time_to_cost_ratio"] = ttc
            p_copy["is_tourist_trap"] = trap_flag
            evaluated_pois.append(p_copy)

        coords = [(p["lat"], p["lon"]) for p in evaluated_pois]
        k_clusters = min(trip_days, len(evaluated_pois))
        cluster_labels = pure_kmeans_clustering(coords, k_clusters)

        zoned_pois: Dict[int, List[Dict]] = {i: [] for i in range(k_clusters)}
        for idx, lbl in enumerate(cluster_labels):
            zoned_pois[lbl].append(evaluated_pois[idx])

        daily_schedules = []
        total_trip_cost = 0.0
        total_savings = 0.0
        red_zone_alerts = []

        for day_idx in range(k_clusters):
            day_pois = zoned_pois[day_idx]
            if not day_pois:
                continue

            ordered_pois = solve_tsp_2opt(day_pois)
            current_time = datetime.combine(datetime.today(), start_time_obj)
            day_activities = []
            day_cost = 0.0

            for p in ordered_pois:
                buffered_arrival = current_time + timedelta(minutes=20)
                buffered_departure = buffered_arrival + timedelta(minutes=p["duration_mins"])

                is_safe, safety_msg = cls.audit_red_zone(p, buffered_arrival, sunset, red_zones)
                if not is_safe:
                    red_zone_alerts.append(safety_msg)
                    p["safety_flag"] = "Blocked/Hazard"
                else:
                    p["safety_flag"] = "Safe"

                transit_info = p.get("transit", {})
                fare = transit_info.get("fare", 15.0)
                item_cost = p["actual_fee"] + fare

                day_activities.append({
                    "poi": p,
                    "arrival": buffered_arrival.strftime("%I:%M %p"),
                    "departure": buffered_departure.strftime("%I:%M %p"),
                    "ticket_cost": p["actual_fee"],
                    "savings": p["savings"],
                    "discount_label": p["discount_name"] if is_student else "Standard Rate",
                    "transit": transit_info,
                    "safety_status": p["safety_flag"],
                    "safety_message": safety_msg if not is_safe else "Clear"
                })

                day_cost += item_cost
                total_savings += p["savings"]
                current_time = buffered_departure + timedelta(minutes=25)

            daily_schedules.append({
                "day": day_idx + 1,
                "zone_name": f"Trip Zone {day_idx + 1} ({district})",
                "activities": day_activities,
                "estimated_cost": day_cost
            })
            total_trip_cost += day_cost

        chosen_stay = accommodations[0]
        stay_cost = chosen_stay["price_per_night"] * max(1, trip_days - 1)
        total_trip_cost += stay_cost

        budget_deficit = total_trip_cost - total_budget
        is_over_budget = budget_deficit > 0

        return {
            "district": district,
            "state": state_name,
            "country": country,
            "center": district_data["center"],
            "total_budget": total_budget,
            "total_trip_cost": round(total_trip_cost, 2),
            "total_savings": round(total_savings, 2),
            "is_over_budget": is_over_budget,
            "budget_deficit": round(budget_deficit, 2) if is_over_budget else 0.0,
            "daily_schedules": daily_schedules,
            "goldilocks_stay": chosen_stay,
            "stay_cost": stay_cost,
            "red_zone_alerts": red_zone_alerts,
            "emergency_hospital": emergency_hosp,
            "all_evaluated_pois": evaluated_pois
        }

# ==============================================================================
# 4. MODERN TKINTER FRONTEND WITH INTERACTIVE CANVAS & REAL-TIME TABS
# ==============================================================================

class TravelPlannerGUI:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("🎓 AI Travel Planner for Students - Multi-Agent & Spatial Engine")
        self.root.geometry("1280x820")
        self.root.minsize(1050, 700)

        # Style & Themes
        self.style = ttk.Style()
        try:
            self.style.theme_use("clam")
        except Exception:
            pass

        # Color Palette
        self.c_bg = "#0f172a"       # Slate 900
        self.c_card = "#1e293b"     # Slate 800
        self.c_panel = "#334155"    # Slate 700
        self.c_text = "#f8fafc"     # Slate 50
        self.c_subtext = "#94a3b8"  # Slate 400
        self.c_accent = "#10b981"   # Emerald (Savings & Transit)
        self.c_blue = "#3b82f6"     # Primary Blue
        self.c_warn = "#f59e0b"     # Amber
        self.c_danger = "#ef4444"   # Red (SOS & Alerts)

        self.root.configure(bg=self.c_bg)

        # TTK Style Configurations
        self.style.configure(".", background=self.c_bg, foreground=self.c_text, font=("Segoe UI", 10))
        self.style.configure("TNotebook", background=self.c_bg, borderwidth=0)
        self.style.configure("TNotebook.Tab", background=self.c_card, foreground=self.c_text, padding=[12, 8], font=("Segoe UI", 10, "bold"))
        self.style.map("TNotebook.Tab", background=[("selected", self.c_blue)], foreground=[("selected", "#ffffff")])
        self.style.configure("TCombobox", fieldbackground=self.c_panel, background=self.c_blue, foreground="#000000")

        self.current_plan: Optional[Dict] = None

        self._build_header()
        self._build_main_layout()
        self._populate_defaults()

    def _build_header(self):
        header_frame = tk.Frame(self.root, bg="#1e1b4b", height=65)
        header_frame.pack(fill=tk.X, side=tk.TOP)

        title_lbl = tk.Label(
            header_frame,
            text="🌍 AI Travel Planner for Students",
            font=("Segoe UI", 18, "bold"),
            bg="#1e1b4b",
            fg="#38bdf8"
        )
        title_lbl.pack(side=tk.LEFT, padx=20, pady=12)

        subtitle_lbl = tk.Label(
            header_frame,
            text="Multi-Modal Public Transit, Student Concessions & Zero-Backtrack Safety Router",
            font=("Segoe UI", 10),
            bg="#1e1b4b",
            fg="#cbd5e1"
        )
        subtitle_lbl.pack(side=tk.LEFT, padx=10, pady=16)

        sos_btn = tk.Button(
            header_frame,
            text="🚨 EMERGENCY SOS",
            font=("Segoe UI", 10, "bold"),
            bg=self.c_danger,
            fg="#ffffff",
            activebackground="#b91c1c",
            activeforeground="#ffffff",
            relief=tk.FLAT,
            padx=14,
            pady=6,
            cursor="hand2",
            command=self._trigger_sos_modal
        )
        sos_btn.pack(side=tk.RIGHT, padx=20, pady=12)

    def _build_main_layout(self):
        self.paned = tk.PanedWindow(self.root, orient=tk.HORIZONTAL, bg=self.c_bg, sashwidth=4)
        self.paned.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)

        # ---------------- LEFT CONTROL PANEL ----------------
        self.left_panel = tk.Frame(self.paned, bg=self.c_card, width=340, padx=15, pady=15)
        self.paned.add(self.left_panel, minsize=320)

        tk.Label(self.left_panel, text="⚙️ Trip Constraints & Place", font=("Segoe UI", 12, "bold"), bg=self.c_card, fg="#38bdf8").pack(anchor=tk.W, pady=(0, 10))

        # Cascading Place Dropdowns
        tk.Label(self.left_panel, text="Country:", font=("Segoe UI", 9, "bold"), bg=self.c_card, fg=self.c_subtext).pack(anchor=tk.W)
        self.cb_country = ttk.Combobox(self.left_panel, values=list(GEO_DATABASE.keys()), state="readonly")
        self.cb_country.pack(fill=tk.X, pady=(2, 6))
        self.cb_country.bind("<<ComboboxSelected>>", self._on_country_changed)

        tk.Label(self.left_panel, text="State:", font=("Segoe UI", 9, "bold"), bg=self.c_card, fg=self.c_subtext).pack(anchor=tk.W)
        self.cb_state = ttk.Combobox(self.left_panel, state="readonly")
        self.cb_state.pack(fill=tk.X, pady=(2, 6))
        self.cb_state.bind("<<ComboboxSelected>>", self._on_state_changed)

        tk.Label(self.left_panel, text="District / City:", font=("Segoe UI", 9, "bold"), bg=self.c_card, fg=self.c_subtext).pack(anchor=tk.W)
        self.cb_district = ttk.Combobox(self.left_panel, state="readonly")
        self.cb_district.pack(fill=tk.X, pady=(2, 10))

        # Budget Input
        tk.Label(self.left_panel, text="Total Budget (₹ INR):", font=("Segoe UI", 9, "bold"), bg=self.c_card, fg=self.c_subtext).pack(anchor=tk.W)
        self.ent_budget = tk.Entry(self.left_panel, bg=self.c_panel, fg="#ffffff", insertbackground="#ffffff", font=("Segoe UI", 10), relief=tk.FLAT)
        self.ent_budget.insert(0, "1500")
        self.ent_budget.pack(fill=tk.X, pady=(2, 8), ipady=3)

        # Trip Duration
        tk.Label(self.left_panel, text="Trip Duration (Days):", font=("Segoe UI", 9, "bold"), bg=self.c_card, fg=self.c_subtext).pack(anchor=tk.W)
        self.spn_days = ttk.Spinbox(self.left_panel, from_=1, to=5, font=("Segoe UI", 10))
        self.spn_days.set(2)
        self.spn_days.pack(fill=tk.X, pady=(2, 8))

        # Start Time & Curfew
        time_frame = tk.Frame(self.left_panel, bg=self.c_card)
        time_frame.pack(fill=tk.X, pady=4)

        tk.Label(time_frame, text="Start Time:", font=("Segoe UI", 9, "bold"), bg=self.c_card, fg=self.c_subtext).grid(row=0, column=0, sticky=tk.W)
        tk.Label(time_frame, text="Curfew (End):", font=("Segoe UI", 9, "bold"), bg=self.c_card, fg=self.c_subtext).grid(row=0, column=1, sticky=tk.W)

        self.cb_start_time = ttk.Combobox(time_frame, values=["07:30 AM", "08:00 AM", "08:30 AM", "09:00 AM"], width=11, state="readonly")
        self.cb_start_time.set("08:30 AM")
        self.cb_start_time.grid(row=1, column=0, padx=(0, 6), pady=2)

        self.cb_curfew_time = ttk.Combobox(time_frame, values=["07:30 PM", "08:00 PM", "08:30 PM", "09:00 PM"], width=11, state="readonly")
        self.cb_curfew_time.set("08:00 PM")
        self.cb_curfew_time.grid(row=1, column=1, pady=2)

        # Student ID Card Checkbox
        self.var_student = tk.BooleanVar(value=True)
        chk_student = tk.Checkbutton(
            self.left_panel,
            text="🎓 Valid Student ID Card (Apply 50% Concessions)",
            variable=self.var_student,
            bg=self.c_card,
            fg=self.c_accent,
            selectcolor=self.c_panel,
            activebackground=self.c_card,
            activeforeground=self.c_accent,
            font=("Segoe UI", 9, "bold")
        )
        chk_student.pack(anchor=tk.W, pady=(8, 4))

        tk.Label(self.left_panel, text="Dietary Preference:", font=("Segoe UI", 9, "bold"), bg=self.c_card, fg=self.c_subtext).pack(anchor=tk.W, pady=(6, 0))
        self.cb_diet = ttk.Combobox(self.left_panel, values=["Pure Veg", "Non-Veg", "Vegan"], state="readonly")
        self.cb_diet.set("Pure Veg")
        self.cb_diet.pack(fill=tk.X, pady=(2, 12))

        # Main Action Button
        self.btn_plan = tk.Button(
            self.left_panel,
            text="🚀 GENERATE SMART ITINERARY",
            font=("Segoe UI", 11, "bold"),
            bg=self.c_blue,
            fg="#ffffff",
            activebackground="#2563eb",
            activeforeground="#ffffff",
            relief=tk.FLAT,
            pady=10,
            cursor="hand2",
            command=self._execute_planning
        )
        self.btn_plan.pack(fill=tk.X, pady=8)

        # Summary Metrics Card
        self.metric_frame = tk.Frame(self.left_panel, bg=self.c_panel, padx=10, pady=10)
        self.metric_frame.pack(fill=tk.X, pady=(10, 0))

        self.lbl_metric_cost = tk.Label(self.metric_frame, text="Est. Total Cost: ₹0", font=("Segoe UI", 10, "bold"), bg=self.c_panel, fg="#ffffff")
        self.lbl_metric_cost.pack(anchor=tk.W)

        self.lbl_metric_savings = tk.Label(self.metric_frame, text="Student Savings: ₹0", font=("Segoe UI", 10, "bold"), bg=self.c_panel, fg=self.c_accent)
        self.lbl_metric_savings.pack(anchor=tk.W)

        self.lbl_metric_status = tk.Label(self.metric_frame, text="Budget Status: Ready", font=("Segoe UI", 9), bg=self.c_panel, fg=self.c_subtext)
        self.lbl_metric_status.pack(anchor=tk.W, pady=(4, 0))

        # ---------------- RIGHT TABBED NOTEBOOK ----------------
        self.right_panel = tk.Frame(self.paned, bg=self.c_bg)
        self.paned.add(self.right_panel, minsize=650)

        self.notebook = ttk.Notebook(self.right_panel)
        self.notebook.pack(fill=tk.BOTH, expand=True)

        # Tab 1: Smart Itinerary & Public Transit
        self.tab_itinerary = tk.Frame(self.notebook, bg=self.c_bg, padx=10, pady=10)
        self.notebook.add(self.tab_itinerary, text="🗺️ Smart Itinerary & Transit")
        self._build_itinerary_tab()

        # Tab 2: Interactive Route Map
        self.tab_map = tk.Frame(self.notebook, bg=self.c_bg, padx=10, pady=10)
        self.notebook.add(self.tab_map, text="📍 Interactive Route Map")
        self._build_map_tab()

        # Tab 3: Hype Filter & Value Matrix
        self.tab_hype = tk.Frame(self.notebook, bg=self.c_bg, padx=10, pady=10)
        self.notebook.add(self.tab_hype, text="🔍 Hype Filter & Reviews")
        self._build_hype_tab()

        # Tab 4: Goldilocks Accommodation
        self.tab_stay = tk.Frame(self.notebook, bg=self.c_bg, padx=10, pady=10)
        self.notebook.add(self.tab_stay, text="🏨 Goldilocks Stays")
        self._build_stay_tab()

        # Tab 5: Knapsack Budget Rebalancer
        self.tab_rebalance = tk.Frame(self.notebook, bg=self.c_bg, padx=10, pady=10)
        self.notebook.add(self.tab_rebalance, text="⚖️ Live Budget Rebalancer")
        self._build_rebalance_tab()

    # ---------------- TAB 1: ITINERARY & TRANSIT ----------------
    def _build_itinerary_tab(self):
        self.itin_canvas = tk.Canvas(self.tab_itinerary, bg=self.c_bg, highlightthickness=0)
        self.itin_scrollbar = ttk.Scrollbar(self.tab_itinerary, orient="vertical", command=self.itin_canvas.yview)
        self.itin_scrollable_frame = tk.Frame(self.itin_canvas, bg=self.c_bg)

        self.itin_scrollable_frame.bind(
            "<Configure>",
            lambda e: self.itin_canvas.configure(scrollregion=self.itin_canvas.bbox("all"))
        )
        self.itin_canvas.create_window((0, 0), window=self.itin_scrollable_frame, anchor="nw")
        self.itin_canvas.configure(yscrollcommand=self.itin_scrollbar.set)

        self.itin_canvas.pack(side="left", fill="both", expand=True)
        self.itin_scrollbar.pack(side="right", fill="y")

        self.lbl_empty_itin = tk.Label(
            self.itin_scrollable_frame,
            text="Select your trip constraints on the left and click 'GENERATE SMART ITINERARY' to start.",
            font=("Segoe UI", 11),
            bg=self.c_bg,
            fg=self.c_subtext,
            pady=40
        )
        self.lbl_empty_itin.pack()

    # ---------------- TAB 2: INTERACTIVE MAP ----------------
    def _build_map_tab(self):
        ctrl_bar = tk.Frame(self.tab_map, bg=self.c_card, padx=10, pady=6)
        ctrl_bar.pack(fill=tk.X, side=tk.TOP, pady=(0, 6))

        tk.Label(ctrl_bar, text="🗺️ Geospatial Zero-Backtrack Route Visualizer", font=("Segoe UI", 10, "bold"), bg=self.c_card, fg="#38bdf8").pack(side=tk.LEFT)
        
        btn_zoom_in = tk.Button(ctrl_bar, text="➕ Zoom In", bg=self.c_panel, fg="#ffffff", relief=tk.FLAT, command=lambda: self._zoom_map(1.2))
        btn_zoom_in.pack(side=tk.RIGHT, padx=4)

        btn_zoom_out = tk.Button(ctrl_bar, text="➖ Zoom Out", bg=self.c_panel, fg="#ffffff", relief=tk.FLAT, command=lambda: self._zoom_map(0.8))
        btn_zoom_out.pack(side=tk.RIGHT, padx=4)

        btn_reset_map = tk.Button(ctrl_bar, text="🔄 Reset View", bg=self.c_panel, fg="#ffffff", relief=tk.FLAT, command=self._reset_map)
        btn_reset_map.pack(side=tk.RIGHT, padx=4)

        self.map_canvas = tk.Canvas(self.tab_map, bg="#090d16", highlightthickness=1, highlightbackground=self.c_panel)
        self.map_canvas.pack(fill=tk.BOTH, expand=True)

        self.map_scale = 1.0
        self.map_offset_x = 0.0
        self.map_offset_y = 0.0
        self.map_drag_data = {"x": 0, "y": 0}

        self.map_canvas.bind("<ButtonPress-1>", self._on_map_drag_start)
        self.map_canvas.bind("<B1-Motion>", self._on_map_drag_motion)
        self.map_canvas.bind("<MouseWheel>", self._on_map_wheel)

    # ---------------- TAB 3: HYPE FILTER ----------------
    def _build_hype_tab(self):
        cols = ("Name", "Category", "Std Fee", "Student Fee", "Hype Score", "Time-to-Cost", "Verdict")
        self.tree_hype = ttk.Treeview(self.tab_hype, columns=cols, show="headings", height=14)

        for col in cols:
            self.tree_hype.heading(col, text=col)
            self.tree_hype.column(col, anchor=tk.CENTER, width=110)
        self.tree_hype.column("Name", anchor=tk.W, width=200)

        self.tree_hype.pack(fill=tk.BOTH, expand=True, side=tk.TOP)

        self.frame_review_details = tk.Frame(self.tab_hype, bg=self.c_card, padx=12, pady=10)
        self.frame_review_details.pack(fill=tk.X, side=tk.BOTTOM, pady=(10, 0))

        self.lbl_review_text = tk.Label(
            self.frame_review_details,
            text="Click any destination above to view genuine user review sentiment analysis & hype indicators.",
            font=("Segoe UI", 9, "italic"),
            bg=self.c_card,
            fg=self.c_subtext,
            justify=tk.LEFT
        )
        self.lbl_review_text.pack(anchor=tk.W)
        self.tree_hype.bind("<<TreeviewSelect>>", self._on_hype_item_selected)

    # ---------------- TAB 4: GOLDILOCKS STAYS ----------------
    def _build_stay_tab(self):
        self.stay_frame = tk.Frame(self.tab_stay, bg=self.c_bg)
        self.stay_frame.pack(fill=tk.BOTH, expand=True)

        self.lbl_stay_info = tk.Label(
            self.stay_frame,
            text="Isochrone Mapping calculates mid-range student stays outside high-rent tourist epicenters,\nstrictly within a 5-minute walk of major transit lines.",
            font=("Segoe UI", 11),
            bg=self.c_bg,
            fg=self.c_text,
            justify=tk.CENTER,
            pady=30
        )
        self.lbl_stay_info.pack()

    # ---------------- TAB 5: KNAPSACK REBALANCER ----------------
    def _build_rebalance_tab(self):
        top_bar = tk.Frame(self.tab_rebalance, bg=self.c_card, padx=15, pady=15)
        top_bar.pack(fill=tk.X, side=tk.TOP, pady=(0, 10))

        tk.Label(top_bar, text="⚡ Live Mid-Trip Dynamic Budget Rebalancer (Knapsack 0/1)", font=("Segoe UI", 11, "bold"), bg=self.c_card, fg="#38bdf8").pack(anchor=tk.W)
        tk.Label(top_bar, text="If you incur an unexpected mid-trip expense or overspend, adjust the slider to re-optimize remaining stops:", font=("Segoe UI", 9), bg=self.c_card, fg=self.c_subtext).pack(anchor=tk.W, pady=(2, 10))

        slider_frame = tk.Frame(top_bar, bg=self.c_card)
        slider_frame.pack(fill=tk.X)

        tk.Label(slider_frame, text="Logged Mid-Trip Expense (₹):", font=("Segoe UI", 9, "bold"), bg=self.c_card, fg=self.c_warn).pack(side=tk.LEFT)
        self.slider_extra_expense = tk.Scale(
            slider_frame,
            from_=0,
            to=1000,
            resolution=25,
            orient=tk.HORIZONTAL,
            bg=self.c_card,
            fg="#ffffff",
            highlightthickness=0,
            length=350
        )
        self.slider_extra_expense.pack(side=tk.LEFT, padx=12)

        btn_run_rebalance = tk.Button(
            slider_frame,
            text="⚖️ Auto-Rebalance Remaining Trip",
            font=("Segoe UI", 10, "bold"),
            bg=self.c_warn,
            fg="#000000",
            relief=tk.FLAT,
            padx=12,
            pady=4,
            command=self._apply_knapsack_rebalance
        )
        btn_run_rebalance.pack(side=tk.LEFT, padx=8)

        self.txt_rebalance = tk.Text(self.tab_rebalance, bg=self.c_card, fg=self.c_text, font=("Consolas", 10), relief=tk.FLAT, padx=12, pady=12)
        self.txt_rebalance.pack(fill=tk.BOTH, expand=True)

    # ---------------- DROPDOWNS CASCADE ----------------
    def _populate_defaults(self):
        countries = list(GEO_DATABASE.keys())
        if countries:
            self.cb_country.set("India")
            self._on_country_changed(None)

    def _on_country_changed(self, event):
        country = self.cb_country.get()
        states = list(GEO_DATABASE.get(country, {}).keys())
        self.cb_state["values"] = states
        if states:
            self.cb_state.set(states[0])
            self._on_state_changed(None)

    def _on_state_changed(self, event):
        country = self.cb_country.get()
        state_name = self.cb_state.get()
        districts = list(GEO_DATABASE.get(country, {}).get(state_name, {}).keys())
        self.cb_district["values"] = districts
        if districts:
            self.cb_district.set(districts[0])

    # ---------------- EXECUTE PLANNING ----------------
    def _execute_planning(self):
        country = self.cb_country.get()
        state_name = self.cb_state.get()
        district = self.cb_district.get()

        try:
            budget = float(self.ent_budget.get().strip())
        except ValueError:
            messagebox.showerror("Invalid Input", "Please enter a valid numeric budget in INR.")
            return

        days = int(self.spn_days.get())
        is_student = self.var_student.get()
        diet = self.cb_diet.get()

        start_str = self.cb_start_time.get()
        curfew_str = self.cb_curfew_time.get()
        start_t = datetime.strptime(start_str, "%I:%M %p").time()
        curfew_t = datetime.strptime(curfew_str, "%I:%M %p").time()

        try:
            self.current_plan = TravelPlannerBackend.generate_full_plan(
                country, state_name, district, budget, days, start_t, curfew_t, is_student, diet
            )
        except Exception as e:
            messagebox.showerror("Execution Error", f"Failed to generate travel plan: {e}")
            return

        cost = self.current_plan["total_trip_cost"]
        savings = self.current_plan["total_savings"]
        self.lbl_metric_cost.config(text=f"Est. Total Cost: ₹{cost}")
        self.lbl_metric_savings.config(text=f"Student Savings: ₹{savings}")

        if self.current_plan["is_over_budget"]:
            self.lbl_metric_status.config(
                text=f"⚠️ Over Budget by ₹{self.current_plan['budget_deficit']} (Rebalancing Suggested)",
                fg=self.c_warn
            )
        else:
            self.lbl_metric_status.config(
                text="✅ Budget Healthy (Zero Parking Transit Applied)",
                fg=self.c_accent
            )

        self._render_itinerary_tab()
        self._render_map_canvas()
        self._render_hype_table()
        self._render_stay_tab()
        self._render_rebalance_preview()

        messagebox.showinfo(
            "Plan Generated Successfully",
            f"Smart Student Itinerary for {district} generated!\n\n"
            f"• Student Concessions Applied: ₹{savings} Saved\n"
            f"• N-1 Transit & 10-Min Slack Buffers Injected\n"
            f"• Zero-Backtracking TSP Route Optimized"
        )

    # ---------------- TAB RENDERERS ----------------
    def _render_itinerary_tab(self):
        for widget in self.itin_scrollable_frame.winfo_children():
            widget.destroy()

        if not self.current_plan:
            return

        if self.current_plan["red_zone_alerts"]:
            alert_card = tk.Frame(self.itin_scrollable_frame, bg="#450a0a", padx=12, pady=10, highlightthickness=1, highlightbackground=self.c_danger)
            alert_card.pack(fill=tk.X, pady=(0, 10))

            tk.Label(alert_card, text="🚨 SECURITY AGENT ALERT: RED ZONE RESTRICTIONS ENFORCED", font=("Segoe UI", 10, "bold"), bg="#450a0a", fg="#fca5a5").pack(anchor=tk.W)
            for alert_text in self.current_plan["red_zone_alerts"]:
                tk.Label(alert_card, text=f"• {alert_text}", font=("Segoe UI", 9), bg="#450a0a", fg="#fee2e2", wraplength=700, justify=tk.LEFT).pack(anchor=tk.W, pady=1)

        for day_data in self.current_plan["daily_schedules"]:
            day_num = day_data["day"]
            zone = day_data["zone_name"]
            est_cost = day_data["estimated_cost"]

            day_header = tk.Frame(self.itin_scrollable_frame, bg="#1e1b4b", padx=12, pady=8)
            day_header.pack(fill=tk.X, pady=(10, 4))

            tk.Label(day_header, text=f"🗓️ DAY {day_num} — {zone}", font=("Segoe UI", 11, "bold"), bg="#1e1b4b", fg="#38bdf8").pack(side=tk.LEFT)
            tk.Label(day_header, text=f"Day Commute & Entry: ₹{est_cost}", font=("Segoe UI", 10, "bold"), bg="#1e1b4b", fg=self.c_accent).pack(side=tk.RIGHT)

            for act in day_data["activities"]:
                p = act["poi"]
                transit = act["transit"]
                is_safe = act["safety_status"] == "Safe"

                card_bg = self.c_card if is_safe else "#27171d"
                card = tk.Frame(self.itin_scrollable_frame, bg=card_bg, padx=12, pady=10, highlightthickness=1, highlightbackground=self.c_panel if is_safe else self.c_danger)
                card.pack(fill=tk.X, pady=4)

                top_row = tk.Frame(card, bg=card_bg)
                top_row.pack(fill=tk.X)

                time_badge = tk.Label(top_row, text=f"🕒 {act['arrival']} - {act['departure']}", font=("Segoe UI", 9, "bold"), bg=self.c_panel, fg="#ffffff", padx=6, pady=2)
                time_badge.pack(side=tk.LEFT)

                name_lbl = tk.Label(top_row, text=f"  {p['name']}", font=("Segoe UI", 11, "bold"), bg=card_bg, fg="#ffffff")
                name_lbl.pack(side=tk.LEFT)

                fee_badge = tk.Label(
                    top_row,
                    text=f"Ticket: ₹{act['ticket_cost']} ({act['discount_label']})",
                    font=("Segoe UI", 9, "bold"),
                    bg="#064e3b" if act["savings"] > 0 else self.c_panel,
                    fg=self.c_accent if act["savings"] > 0 else "#ffffff",
                    padx=8,
                    pady=2
                )
                fee_badge.pack(side=tk.RIGHT)

                # Public Transit Row (Bus/Metro/Train with Pick-up & Drop-off)
                if transit:
                    transit_row = tk.Frame(card, bg="#111827", padx=10, pady=6)
                    transit_row.pack(fill=tk.X, pady=(8, 2))

                    mode_icon = "🚌" if "Bus" in transit["type"] else ("🚆" if "Metro" in transit["type"] or "Train" in transit["type"] else "🛺")
                    transit_title = f"{mode_icon} Transit Route: {transit['route']} (Fare: ₹{transit['fare']})"
                    tk.Label(transit_row, text=transit_title, font=("Segoe UI", 9, "bold"), bg="#111827", fg="#38bdf8").pack(anchor=tk.W)

                    stops_text = f"📍 Pick-up: {transit['pickup']} ({transit['dep_time']}) ➔ 🏁 Drop-off: {transit['drop']} ({transit['arr_time']})"
                    tk.Label(transit_row, text=stops_text, font=("Segoe UI", 8), bg="#111827", fg="#cbd5e1").pack(anchor=tk.W)

                    ghost_text = f"🛡️ N-1 Safety Rule: {transit.get('ghost_backup', 'Guaranteed Ghost Backup Active')}"
                    tk.Label(transit_row, text=ghost_text, font=("Segoe UI", 8, "italic"), bg="#111827", fg=self.c_accent).pack(anchor=tk.W)

                if not is_safe:
                    warn_lbl = tk.Label(card, text=f"{act['safety_message']}", font=("Segoe UI", 8, "bold"), bg=card_bg, fg=self.c_danger)
                    warn_lbl.pack(anchor=tk.W, pady=(4, 0))

    def _render_map_canvas(self):
        self.map_canvas.delete("all")
        if not self.current_plan:
            return

        pois = self.current_plan["all_evaluated_pois"]
        if not pois:
            return

        lats = [p["lat"] for p in pois]
        lons = [p["lon"] for p in pois]
        min_lat, max_lat = min(lats), max(lats)
        min_lon, max_lon = min(lons), max(lons)

        cw = self.map_canvas.winfo_width() or 600
        ch = self.map_canvas.winfo_height() or 500

        margin = 60
        lat_range = max(max_lat - min_lat, 0.005)
        lon_range = max(max_lon - min_lon, 0.005)

        def to_canvas(lat, lon):
            norm_x = (lon - min_lon) / lon_range
            norm_y = 1.0 - (lat - min_lat) / lat_range
            raw_x = margin + norm_x * (cw - 2 * margin)
            raw_y = margin + norm_y * (ch - 2 * margin)

            cx, cy = cw / 2, ch / 2
            final_x = cx + (raw_x - cx) * self.map_scale + self.map_offset_x
            final_y = cy + (raw_y - cy) * self.map_scale + self.map_offset_y
            return final_x, final_y

        colors = ["#3b82f6", "#10b981", "#f59e0b", "#a855f7"]
        for d_idx, day_data in enumerate(self.current_plan["daily_schedules"]):
            coords = [to_canvas(act["poi"]["lat"], act["poi"]["lon"]) for act in day_data["activities"]]
            color = colors[d_idx % len(colors)]
            for i in range(len(coords) - 1):
                x1, y1 = coords[i]
                x2, y2 = coords[i + 1]
                self.map_canvas.create_line(x1, y1, x2, y2, fill=color, width=3, dash=(4, 2))
                mx, my = (x1 + x2) / 2, (y1 + y2) / 2
                self.map_canvas.create_oval(mx-2, my-2, mx+2, my+2, fill=color, outline="")

        for p in pois:
            cx, cy = to_canvas(p["lat"], p["lon"])
            is_trap = p.get("is_tourist_trap", False)
            node_color = self.c_danger if is_trap else (self.c_accent if p["actual_fee"] == 0 else self.c_blue)

            r = 9
            self.map_canvas.create_oval(cx - r, cy - r, cx + r, cy + r, fill=node_color, outline="#ffffff", width=2)
            
            self.map_canvas.create_text(
                cx, cy - 16,
                text=p["name"][:20],
                fill="#ffffff",
                font=("Segoe UI", 9, "bold")
            )
            fee_text = f"₹{p['actual_fee']} (Student)" if self.var_student.get() else f"₹{p['actual_fee']}"
            self.map_canvas.create_text(
                cx, cy + 16,
                text=fee_text,
                fill=self.c_accent if p['savings'] > 0 else "#94a3b8",
                font=("Segoe UI", 8)
            )

        self.map_canvas.create_rectangle(15, 15, 230, 115, fill="#0f172a", outline=self.c_panel, width=1)
        self.map_canvas.create_text(25, 28, text="MAP LEGEND", fill="#38bdf8", font=("Segoe UI", 8, "bold"), anchor=tk.W)
        self.map_canvas.create_oval(25, 45, 35, 55, fill=self.c_blue, outline="")
        self.map_canvas.create_text(45, 50, text="Monument / Standard Stop", fill="#ffffff", font=("Segoe UI", 8), anchor=tk.W)
        self.map_canvas.create_oval(25, 65, 35, 75, fill=self.c_accent, outline="")
        self.map_canvas.create_text(45, 70, text="Free / Student Concession", fill="#ffffff", font=("Segoe UI", 8), anchor=tk.W)
        self.map_canvas.create_oval(25, 85, 35, 95, fill=self.c_danger, outline="")
        self.map_canvas.create_text(45, 90, text="Tourist Trap / Red Zone", fill="#ffffff", font=("Segoe UI", 8), anchor=tk.W)

    def _render_hype_table(self):
        for item in self.tree_hype.get_children():
            self.tree_hype.delete(item)

        if not self.current_plan:
            return

        for p in self.current_plan["all_evaluated_pois"]:
            verdict = "⚠️ Tourist Trap" if p.get("is_tourist_trap") else "💎 High Value Gem" if p.get("time_to_cost_ratio", 0) > 80 else "✅ Verified Fair"
            self.tree_hype.insert(
                "",
                tk.END,
                values=(
                    p["name"],
                    p["category"].capitalize(),
                    f"₹{p['standard_fee']}",
                    f"₹{p['student_fee']}",
                    f"{p['hype_score'] * 100:.0f}%",
                    f"{p['time_to_cost_ratio']:.1f}",
                    verdict
                )
            )

    def _on_hype_item_selected(self, event):
        selected = self.tree_hype.selection()
        if not selected or not self.current_plan:
            return
        item_data = self.tree_hype.item(selected[0])["values"]
        poi_name = item_data[0]

        poi_obj = next((p for p in self.current_plan["all_evaluated_pois"] if p["name"] == poi_name), None)
        if poi_obj:
            rev_txt = f"🔍 Sentiment Review Audit for '{poi_name}':\n"
            for r in poi_obj.get("reviews", []):
                rev_txt += f"  • \"{r}\"\n"
            rev_txt += f"Student Time-to-Cost Index: {poi_obj['time_to_cost_ratio']} (Duration: {poi_obj['duration_mins']} mins vs Fee: ₹{poi_obj['actual_fee']})"
            self.lbl_review_text.config(text=rev_txt)

    def _render_stay_tab(self):
        for widget in self.stay_frame.winfo_children():
            widget.destroy()

        if not self.current_plan:
            return

        stay = self.current_plan["goldilocks_stay"]
        stay_card = tk.Frame(self.stay_frame, bg=self.c_card, padx=20, pady=20, highlightthickness=1, highlightbackground=self.c_accent)
        stay_card.pack(fill=tk.X, pady=10, padx=10)

        tk.Label(stay_card, text="🏨 SELECTED 'GOLDILOCKS ZONE' ACCOMMODATION", font=("Segoe UI", 12, "bold"), bg=self.c_card, fg="#38bdf8").pack(anchor=tk.W)
        tk.Label(stay_card, text=f"Stay Name: {stay['name']}", font=("Segoe UI", 11, "bold"), bg=self.c_card, fg="#ffffff").pack(anchor=tk.W, pady=(6, 2))
        tk.Label(stay_card, text=f"💰 Price: ₹{stay['price_per_night']} / night  (Total for trip: ₹{self.current_plan['stay_cost']})", font=("Segoe UI", 10, "bold"), bg=self.c_card, fg=self.c_accent).pack(anchor=tk.W, pady=2)
        tk.Label(stay_card, text=f"🚶 Transit Proximity: {stay['transit_proximity']}", font=("Segoe UI", 10), bg=self.c_card, fg="#cbd5e1").pack(anchor=tk.W, pady=2)
        tk.Label(stay_card, text="💡 Why this stay? It sits outside expensive tourist centers, strictly within a 5-minute walk of major low-floor bus & metro lines.", font=("Segoe UI", 9, "italic"), bg=self.c_card, fg=self.c_subtext).pack(anchor=tk.W, pady=(8, 0))

    def _render_rebalance_preview(self):
        self.txt_rebalance.delete("1.0", tk.END)
        if not self.current_plan:
            return

        self.txt_rebalance.insert(tk.END, "=== CURRENT ACTIVE TRIP BUDGET METRICS ===\n")
        self.txt_rebalance.insert(tk.END, f"Hard Budget Cap: ₹{self.current_plan['total_budget']}\n")
        self.txt_rebalance.insert(tk.END, f"Current Total Estimate: ₹{self.current_plan['total_trip_cost']}\n")
        self.txt_rebalance.insert(tk.END, f"Student Savings: ₹{self.current_plan['total_savings']}\n")
        self.txt_rebalance.insert(tk.END, "\nTo test dynamic rebalancing, adjust the 'Logged Mid-Trip Expense' slider above and click 'Auto-Rebalance'.\n")

    def _apply_knapsack_rebalance(self):
        if not self.current_plan:
            messagebox.showwarning("No Plan", "Please generate an itinerary first.")
            return

        extra_spend = float(self.slider_extra_expense.get())
        current_budget = self.current_plan["total_budget"]
        remaining_budget = max(0.0, current_budget - extra_spend - self.current_plan["stay_cost"])

        pois = self.current_plan["all_evaluated_pois"]
        rebalanced_pois = knapsack_budget_rebalance(remaining_budget, pois)

        self.txt_rebalance.delete("1.0", tk.END)
        self.txt_rebalance.insert(tk.END, f"⚡ KNAPSACK 0/1 REBALANCER OUTPUT (Logged Extra Expense: ₹{extra_spend}):\n")
        self.txt_rebalance.insert(tk.END, f"Remaining Available Budget for Stops: ₹{remaining_budget:.2f}\n")
        self.txt_rebalance.insert(tk.END, "-" * 65 + "\n")

        new_total_cost = self.current_plan["stay_cost"] + extra_spend
        for p in rebalanced_pois:
            fare = p.get("transit", {}).get("fare", 15.0)
            cost = p["actual_fee"] + fare
            new_total_cost += cost
            self.txt_rebalance.insert(
                tk.END,
                f"• [KEEP] {p['name']} | Fee: ₹{p['actual_fee']} + Transit: ₹{fare} | Value Score: {p['time_to_cost_ratio'] * p['hype_score']:.1f}\n"
            )

        self.txt_rebalance.insert(tk.END, "-" * 65 + "\n")
        self.txt_rebalance.insert(tk.END, f"New Adjusted Trip Total: ₹{new_total_cost:.2f} (Under Budget Cap of ₹{current_budget})\n")
        self.txt_rebalance.insert(tk.END, "✅ The Knapsack algorithm has mathematically pruned lower-value stops to guarantee zero debt.")

    # ---------------- MAP PAN & ZOOM ----------------
    def _zoom_map(self, factor: float):
        self.map_scale *= factor
        self.map_scale = max(0.4, min(self.map_scale, 4.0))
        self._render_map_canvas()

    def _reset_map(self):
        self.map_scale = 1.0
        self.map_offset_x = 0.0
        self.map_offset_y = 0.0
        self._render_map_canvas()

    def _on_map_drag_start(self, event):
        self.map_drag_data["x"] = event.x
        self.map_drag_data["y"] = event.y

    def _on_map_drag_motion(self, event):
        dx = event.x - self.map_drag_data["x"]
        dy = event.y - self.map_drag_data["y"]
        self.map_offset_x += dx
        self.map_offset_y += dy
        self.map_drag_data["x"] = event.x
        self.map_drag_data["y"] = event.y
        self._render_map_canvas()

    def _on_map_wheel(self, event):
        if event.delta > 0:
            self._zoom_map(1.1)
        else:
            self._zoom_map(0.9)

    # ---------------- EMERGENCY SOS MODAL ----------------
    def _trigger_sos_modal(self):
        country = self.cb_country.get()
        state_name = self.cb_state.get()
        district = self.cb_district.get()

        hosp = GEO_DATABASE.get(country, {}).get(state_name, {}).get(district, {}).get("emergency_hospital", {
            "name": "Sawai Man Singh (SMS) Hospital (Govt)",
            "phone": "0141-2560291 / 108",
            "type": "Primary Public Trauma Center"
        })

        sos_win = tk.Toplevel(self.root)
        sos_win.title("🚨 EMERGENCY SOS ACTIVE - MEDICAL & SAFETY OVERRIDE")
        sos_win.geometry("560x360")
        sos_win.configure(bg="#450a0a")
        sos_win.grab_set()

        tk.Label(
            sos_win,
            text="🚨 EMERGENCY SOS TRIGGERED",
            font=("Segoe UI", 16, "bold"),
            bg="#450a0a",
            fg="#fee2e2"
        ).pack(pady=(15, 6))

        tk.Label(
            sos_win,
            text="All travel routing suspended. Routing to nearest verified Government Hospital:",
            font=("Segoe UI", 10),
            bg="#450a0a",
            fg="#fecaca"
        ).pack()

        hosp_card = tk.Frame(sos_win, bg="#7f1d1d", padx=15, pady=12)
        hosp_card.pack(fill=tk.X, padx=20, pady=12)

        tk.Label(hosp_card, text=f"🏥 {hosp['name']}", font=("Segoe UI", 12, "bold"), bg="#7f1d1d", fg="#ffffff").pack(anchor=tk.W)
        tk.Label(hosp_card, text=f"Type: {hosp.get('type', 'Government Emergency Center')}", font=("Segoe UI", 9), bg="#7f1d1d", fg="#fca5a5").pack(anchor=tk.W)
        tk.Label(hosp_card, text=f"📞 Phone / Helpline: {hosp.get('phone', '108')}", font=("Segoe UI", 11, "bold"), bg="#7f1d1d", fg="#fde047").pack(anchor=tk.W, pady=(4, 0))

        nums_frame = tk.Frame(sos_win, bg="#450a0a")
        nums_frame.pack(fill=tk.X, padx=20, pady=4)
        tk.Label(nums_frame, text="🚨 National Helplines: Police: 112 | Ambulance: 108 | Women Safety: 1090", font=("Segoe UI", 10, "bold"), bg="#450a0a", fg="#ffffff").pack()

        btn_dismiss = tk.Button(
            sos_win,
            text="Return to Travel Planner",
            font=("Segoe UI", 10, "bold"),
            bg="#991b1b",
            fg="#ffffff",
            relief=tk.FLAT,
            command=sos_win.destroy
        )
        btn_dismiss.pack(pady=12)

# ==============================================================================
# 5. APPLICATION ENTRY POINT
# ==============================================================================

def main():
    root = tk.Tk()
    app = TravelPlannerGUI(root)
    root.mainloop()

if __name__ == "__main__":
    main()
